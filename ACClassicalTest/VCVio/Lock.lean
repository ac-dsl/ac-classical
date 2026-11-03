/-
# A PIN lock: a step that holds only within a budget

`LOCK` keeps a secret PIN; Eve may try values. `LOCKIDEAL` refuses every try. They are told apart by
a distinguisher that guesses the PIN, so no *universal* bound below `1` holds (a program asking `|F|`
questions tries them all), and within `q` questions the gap is `q / |F|`. Step 2 proves that gap (a sum over PINs, `sum_le`); step 3 builds a pipeline over
it and prices it. Finding: it needs no `within M` claim. The claim is a universal statement with a symbolic error
(`assumption guess`), the gap is its discharge (`guess_vcv`), and `#strength` composes the budgets (`2 * b`); the
combinators `constructsAgainst_{retarget,seq}_within` give the same composite by hand (last example).
-/
import Mathlib.FieldTheory.Finite.Basic
import ACLang
import ACClassical.VCVio.Cost
import ACClassical.VCVio.Game

open OracleSpec OracleComp AcSpec ACLang ACClassical.VCVio

noncomputable section

namespace ACClassicalTest.Lock

model ACClassical.KlPMF

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

resource LOCK where
  -- A secret PIN. The owner opens the lock; Eve tries values.
  interface A : Open => Opened
  interface E : Try F => Verdict Bool
  state pin : F <-$ uniform F
  rule unlock: on A.Open do reply A.Opened
  rule guess: on E.Try y do reply E.Verdict (decide (y = pin))

resource LOCKIDEAL := LOCK with
  rule guess: on E.Try _ do reply E.Verdict false      -- no guess is ever right

blocking quietL for E of LOCK := skip
blocking quiet for E of LOCKIDEAL := skip

/-! ## The bound within `q` questions (step 2) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The lock's face. -/
abbrev LI : AC.Interface ACClassical.KlPMF := LOCK.H.iface ⊕ᵢ (LOCK.E F).iface

/-- **What a program does against the lock with a fixed PIN**: coins are fair; opening answers; a
guess is answered by whether it is the PIN (`real`), or by `false`. -/
def runL (real : Bool) (pin : F) {β : Type} (D : VProg (LI F) β) : PMF β :=
  OracleComp.construct (C := fun _ => PMF β) PMF.pure
    (fun x _ r => match x, r with
      | .inl n, r => (PMF.uniformOfFintype (Fin (n + 1))).bind r
      | .inr ⟨.inl LOCK.A.Tag.Open, _⟩, r => r ()
      | .inr ⟨.inr LOCK.E.Tag.Try, y⟩, r => r (if real then decide (y = pin) else false))
    D

@[simp] theorem runL_pure (real : Bool) (pin : F) {β : Type} (b : β) :
    runL F real pin (pure b : VProg (LI F) β) = PMF.pure b := rfl

theorem runL_coin (real : Bool) (pin : F) {β : Type} (n : ℕ) (k : Fin (n + 1) → VProg (LI F) β) :
    runL F real pin (coinQ n >>= k) = (PMF.uniformOfFintype (Fin (n + 1))).bind fun u => runL F real pin (k u) := rfl

theorem runL_unlock (real : Bool) (pin : F) {β : Type} (k : PUnit → VProg (LI F) β) :
    runL F real pin (askQ (P := LI F) (Sum.inl LOCK.A.Tag.Open) PUnit.unit >>= k) = runL F real pin (k PUnit.unit) := rfl

theorem runL_guess (real : Bool) (pin : F) {β : Type} (y : F) (k : Bool → VProg (LI F) β) :
    runL F real pin (askQ (P := LI F) (Sum.inr LOCK.E.Tag.Try) y >>= k) =
      runL F real pin (k (if real then decide (y = pin) else false)) := rfl

/-- The probability a program outputs `true`, with the PIN fixed. -/
def val (real : Bool) (pin : F) (D : VProg (LI F) Bool) : ℝ := (runL F real pin D true).toReal

theorem val_coin (real : Bool) (pin : F) (n : ℕ) (k : Fin (n + 1) → VProg (LI F) Bool) :
    val F real pin (coinQ n >>= k) = ((n : ℝ) + 1)⁻¹ * ∑ u, val F real pin (k u) := by
  simp only [val, runL_coin, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Finset.mul_sum]
  rw [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; ring

theorem val_nonneg (real : Bool) (pin : F) (D : VProg (LI F) Bool) : 0 ≤ val F real pin D :=
  ENNReal.toReal_nonneg

theorem val_le_one (real : Bool) (pin : F) (D : VProg (LI F) Bool) : val F real pin D ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

/-- **Real and ideal differ, summed over the PINs, by at most the number of questions**: each question
is a guess at one PIN only; at every other it is answered alike. -/
theorem sum_le (D : VProg (LI F) Bool) (n : ℕ) (hD : D.IsQueryBoundP isAsk n) :
    ∑ pin, |val F true pin D - val F false pin D| ≤ n := by
  induction D using OracleComp.inductionOn generalizing n with
  | pure b => simp [val]
  | query_bind x r ih =>
    rcases x with m | ⟨j, q⟩
    · erw [isQueryBoundP_query_bind_iff] at hD
      change ∑ pin, |val F true pin (coinQ m >>= r) - val F false pin (coinQ m >>= r)| ≤ n
      have hc : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      calc ∑ pin, |val F true pin (coinQ m >>= r) - val F false pin (coinQ m >>= r)|
          ≤ ∑ pin, ((m : ℝ) + 1)⁻¹ * ∑ u : Fin (m + 1), |val F true pin (r u) - val F false pin (r u)| :=
            Finset.sum_le_sum fun pin _ => by
              rw [val_coin, val_coin, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hc]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
        _ = ((m : ℝ) + 1)⁻¹ * ∑ u : Fin (m + 1), ∑ pin, |val F true pin (r u) - val F false pin (r u)| := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ ((m : ℝ) + 1)⁻¹ * ∑ _u : Fin (m + 1), (n : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
              ih u n (by simpa [isAsk] using hD.2 u)) hc
        _ = n := by simp; field_simp
    · rcases j with i | e
      · cases i
        cases q
        erw [isQueryBoundP_query_bind_iff] at hD
        change ∑ pin, |val F true pin (askQ (P := LI F) (Sum.inl LOCK.A.Tag.Open) PUnit.unit >>= r) -
          val F false pin (askQ (P := LI F) (Sum.inl LOCK.A.Tag.Open) PUnit.unit >>= r)| ≤ n
        simp only [val]
        exact (ih PUnit.unit (n - 1) (by simpa [isAsk] using hD.2 PUnit.unit)).trans
          (by exact_mod_cast Nat.sub_le n 1)
      · cases e
        erw [isQueryBoundP_query_bind_iff] at hD
        have hn : 0 < n := hD.1.resolve_left (by simp [isAsk])
        change ∑ pin, |val F true pin (askQ (P := LI F) (Sum.inr LOCK.E.Tag.Try) q >>= r) -
          val F false pin (askQ (P := LI F) (Sum.inr LOCK.E.Tag.Try) q >>= r)| ≤ n
        simp only [val, runL_guess, ite_true, Bool.false_eq_true, ite_false]
        have hk := ih false (n - 1) (by simpa [isAsk] using hD.2 false)
        have hle : ∀ pin, |(runL F true pin (r (decide (q = pin))) true).toReal -
            (runL F false pin (r false) true).toReal| ≤
            (if pin = q then 1 else 0) +
              |(runL F true pin (r false) true).toReal - (runL F false pin (r false) true).toReal| := by
          intro pin
          by_cases h : pin = q
          · subst h
            have h1 := val_nonneg F true pin (r true); have h2 := val_le_one F true pin (r true)
            have h3 := val_nonneg F false pin (r false); have h4 := val_le_one F false pin (r false)
            simp only [val] at h1 h2 h3 h4
            simp only [ite_true, decide_true]
            rw [abs_le]; constructor <;> nlinarith [abs_nonneg ((runL F true pin (r false) true).toReal - (runL F false pin (r false) true).toReal)]
          · simp [h, Ne.symm h]
        calc _ ≤ ∑ pin, ((if pin = q then (1 : ℝ) else 0) + |(runL F true pin (r false) true).toReal -
              (runL F false pin (r false) true).toReal|) := Finset.sum_le_sum fun pin _ => hle pin
          _ = 1 + ∑ pin, |(runL F true pin (r false) true).toReal - (runL F false pin (r false) true).toReal| := by
              rw [Finset.sum_add_distrib]; simp; rfl
          _ ≤ n := by
              have : (n : ℝ) = 1 + ((n - 1 : ℕ) : ℝ) := by
                obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp; ring
              rw [this]; simp only [val] at hk; linarith

/-- **A lock game, run with the PIN fixed, is `runL`**: the handler answers an opening, and a guess by
`real`'s rule, and leaves the PIN alone. -/
theorem game_run (real : Bool) (init : Eff (CIface.empty (C := ACClassical.KlPMF)) (Vals [RegTy.of F]))
    (h : CIface.Handler CIface.empty (LOCK.O F) [RegTy.of F])
    (hO : ∀ q pin, h (Sum.inl LOCK.A.Tag.Open) q (pin, PUnit.unit) = Pure.pure (PUnit.unit, pin, PUnit.unit))
    (hT : ∀ y pin, h (Sum.inr LOCK.E.Tag.Try) y (pin, PUnit.unit) =
      Pure.pure ((if real then decide (y = pin) else false), pin, PUnit.unit))
    (pin : F) (D : VProg (LI F) Bool) :
    toPMF ((simulateQ (gameOf init h).handler D).run (pin, PUnit.unit)) =
      (runL F real pin D).map fun b => (b, (pin, PUnit.unit)) := by
  induction D using OracleComp.inductionOn with
  | pure b => simp [PMF.pure_map]
  | query_bind x r ih =>
    rcases x with m | ⟨j, q⟩
    · change toPMF ((simulateQ (gameOf init h).handler (coinQ m >>= r)).run (pin, PUnit.unit)) =
        (runL F real pin (coinQ m >>= r)).map _
      rw [runL_coin, PMF.map_bind]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, Game.handler, QueryImpl.add_apply_inl, coins, StateT.run_lift, bind_assoc, pure_bind]
      erw [toPMF_query_bind]
      exact congrArg _ (funext fun u => ih u)
    · rcases j with i | e
      · cases i
        cases q
        change toPMF ((simulateQ (gameOf init h).handler
            (askQ (P := LI F) (Sum.inl LOCK.A.Tag.Open) PUnit.unit >>= r)).run (pin, PUnit.unit)) =
          (runL F real pin (askQ (P := LI F) (Sum.inl LOCK.A.Tag.Open) PUnit.unit >>= r)).map _
        rw [runL_unlock]
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_bind, toPMF_bind, Game.handler, QueryImpl.add_apply_inr, gameOf, StateT.run_mk]
        rw [hO]
        have e : Eff.toP (Pure.pure (PUnit.unit, pin, PUnit.unit) : Eff (CIface.empty (C := ACClassical.KlPMF)) (Unit × Vals [RegTy.of (C := ACClassical.KlPMF) F])) =
            pure (PUnit.unit, pin, PUnit.unit) := rfl
        rw [e, toPMF_pure, PMF.pure_bind]
        exact ih PUnit.unit
      · cases e
        change toPMF ((simulateQ (gameOf init h).handler
            (askQ (P := LI F) (Sum.inr LOCK.E.Tag.Try) q >>= r)).run (pin, PUnit.unit)) =
          (runL F real pin (askQ (P := LI F) (Sum.inr LOCK.E.Tag.Try) q >>= r)).map _
        rw [runL_guess]
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_bind, toPMF_bind, Game.handler, QueryImpl.add_apply_inr, gameOf, StateT.run_mk]
        rw [hT]
        have e : Eff.toP (Pure.pure ((if real then decide (q = pin) else false), pin, PUnit.unit) :
            Eff (CIface.empty (C := ACClassical.KlPMF)) (Bool × Vals [RegTy.of (C := ACClassical.KlPMF) F])) =
            pure ((if real then decide (q = pin) else false), pin, PUnit.unit) := rfl
        rw [e, toPMF_pure, PMF.pure_bind]
        exact ih _

/-- **A lock game, in distribution**: the PIN uniform, then the program against that PIN. -/
theorem game_pmf (real : Bool) (init : Eff (CIface.empty (C := ACClassical.KlPMF)) (Vals [RegTy.of F]))
    (h : CIface.Handler CIface.empty (LOCK.O F) [RegTy.of F])
    (hI : toPMF (Eff.toP init) = (PMF.uniformOfFintype F).map fun p => (p, PUnit.unit))
    (hO : ∀ q pin, h (Sum.inl LOCK.A.Tag.Open) q (pin, PUnit.unit) = Pure.pure (PUnit.unit, pin, PUnit.unit))
    (hT : ∀ y pin, h (Sum.inr LOCK.E.Tag.Try) y (pin, PUnit.unit) =
      Pure.pure ((if real then decide (y = pin) else false), pin, PUnit.unit))
    (D : VProg (LI F) Bool) :
    toPMF ((gameOf init h).run D) = (PMF.uniformOfFintype F).bind fun pin => runL F real pin D := by
  unfold Game.run
  simp only [StateT.run'_eq, toPMF_bind, toPMF_map, hI, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun pin => ?_)
  rw [game_run F real init h hO hT pin D]
  rw [PMF.map_comp]; exact PMF.map_id _

/-- A program's acceptance of a lock game is the average over the PINs. -/
theorem accept_avg (real : Bool) (init : Eff (CIface.empty (C := ACClassical.KlPMF)) (Vals [RegTy.of F]))
    (h : CIface.Handler CIface.empty (LOCK.O F) [RegTy.of F])
    (hI : toPMF (Eff.toP init) = (PMF.uniformOfFintype F).map fun p => (p, PUnit.unit))
    (hO : ∀ q pin, h (Sum.inl LOCK.A.Tag.Open) q (pin, PUnit.unit) = Pure.pure (PUnit.unit, pin, PUnit.unit))
    (hT : ∀ y pin, h (Sum.inr LOCK.E.Tag.Try) y (pin, PUnit.unit) =
      Pure.pure ((if real then decide (y = pin) else false), pin, PUnit.unit))
    (D : VProg (LI F) Bool) :
    (𝒟[(gameOf init h).run D] {true}).toReal = (Fintype.card F : ℝ)⁻¹ * ∑ pin, val F real pin D := by
  rw [evalDist_singleton, game_pmf F real init h hI hO hT D]
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Finset.mul_sum, val]
  rw [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

unseal_spec LOCK in
theorem LOCK_eq : LOCK F = (CIface.unsum (CIface.Handler.res (LOCK.init F) (LOCK.handler F))).toConv := rfl

unseal_spec LOCKIDEAL in
theorem LOCKIDEAL_eq : LOCKIDEAL F =
    (CIface.unsum (CIface.Handler.res (LOCKIDEAL.init F) (LOCKIDEAL.handler F))).toConv := rfl

theorem init_real : toPMF (Eff.toP (LOCK.init F)) =
    (PMF.uniformOfFintype F).map fun p => (p, PUnit.unit) := by
  simp [LOCK.init, toPMF_toP, Eff.uniform, Function.comp_def]

theorem init_ideal : toPMF (Eff.toP (LOCKIDEAL.init F)) =
    (PMF.uniformOfFintype F).map fun p => (p, PUnit.unit) := by
  simp [LOCKIDEAL.init, toPMF_toP, Eff.uniform, Function.comp_def]

/-- **Telling the real lock from the ideal one within `q` questions costs at most `q / |F|`.** -/
theorem dist_le (q : ℕ) (D : AC.Distinguisher (LI F)) (hD : D ∈ vcvQueries.cls q) :
    AC.dist D (LOCK F) (LOCKIDEAL F) ≤ (q : ℝ) / Fintype.card F := by
  obtain ⟨D', hb, he⟩ := hD
  rw [AC.dist, he, he, LOCK_eq, LOCKIDEAL_eq, accept_res, accept_res,
    accept_avg F true _ _ (init_real F)
      (fun q pin => by rw [LOCK.handler.eq_def]) (fun y pin => by rw [LOCK.handler.eq_def]; simp) D',
    accept_avg F false _ _ (init_ideal F)
      (fun q pin => by rw [LOCKIDEAL.handler.eq_def])
      (fun y pin => by rw [LOCKIDEAL.handler.eq_def]; simp) D',
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hN : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le F D' q hb)) (inv_nonneg.2 hN.le)

/-- **The lock's gap, as an ac-core statement**: within `q` questions, `LOCK` is `LOCKIDEAL` up to
`q / |F|`. Not true of every distinguisher (`not_universal`). -/
theorem lock_vcv :
    ∀ q, AC.Secure (vcvQueries.cls q) (LOCK F) (AC.Converter.id _) (LOCKIDEAL F) (AC.Converter.id _)
      fun _ => (q : ℝ) / Fintype.card F :=
  fun q => secure_id_iff.2 fun D hD => dist_le F q D hD

/-! ## Step 1's negative half: no bound below `1` holds against every distinguisher -/

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The program that tries both values of `ZMod 2` and says whether one was right. -/
def tryBoth : VProg (LI (ZMod 2)) Bool := do
  let a ← askQ (P := LI (ZMod 2)) (Sum.inr LOCK.E.Tag.Try) (0 : ZMod 2)
  let b ← askQ (P := LI (ZMod 2)) (Sum.inr LOCK.E.Tag.Try) (1 : ZMod 2)
  pure (a || b)

/-- **Two questions tell the two locks apart for certain** (`F = ZMod 2`): so a bound `q / |F|` is
the truth within `q` questions, and no constant below `1` holds against every distinguisher. -/
theorem not_universal : AC.dist (denDist tryBoth) (LOCK (ZMod 2)) (LOCKIDEAL (ZMod 2)) = 1 := by
  rw [AC.dist, obs_denDist, obs_denDist, LOCK_eq, LOCKIDEAL_eq, accept_res, accept_res,
    accept_avg (ZMod 2) true _ _ (init_real _)
      (fun q pin => by rw [LOCK.handler.eq_def]) (fun y pin => by rw [LOCK.handler.eq_def]; simp) tryBoth,
    accept_avg (ZMod 2) false _ _ (init_ideal _)
      (fun q pin => by rw [LOCKIDEAL.handler.eq_def])
      (fun y pin => by rw [LOCKIDEAL.handler.eq_def]; simp) tryBoth]
  have h1 : ∀ pin : ZMod 2, val (ZMod 2) true pin tryBoth = 1 := by
    intro pin
    unfold val tryBoth
    rw [runL_guess, runL_guess, runL_pure]
    have key : ∀ pin : ZMod 2, (decide ((0 : ZMod 2) = pin) || decide ((1 : ZMod 2) = pin)) = true := by decide
    simp only [ite_true, key pin]
    simp
  have h0 : ∀ pin : ZMod 2, val (ZMod 2) false pin tryBoth = 0 := by
    intro pin
    unfold val tryBoth
    rw [runL_guess, runL_guess, runL_pure]
    simp
  simp [h1, h0]


/-- info: 'ACClassicalTest.Lock.lock_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lock_vcv

/-- info: 'ACClassicalTest.Lock.not_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_universal

/-! ## A pipeline over the lock (step 3) -/

resource SERVICE where
  -- The ideal: a service no outsider can break into. Whoever probes it learns nothing.
  interface A : Use => Done
  interface E : Probe F => Verdict Bool
  rule use:   on A.Use do reply A.Done
  rule probe: on E.Probe _ do reply E.Verdict false

blocking quietS for E of SERVICE := skip

-- The first step: the real lock is the ideal one, up to the gap `guess` names.
assumption guess : eps_guess := LOCK ~[eps_guess] LOCKIDEAL

protocol hold where
  assumes lock : LOCK
  builds  lock : LOCKIDEAL
  converter alice at A :=
    on out.Open =>
      lock.Open
      reply out.Opened

claim lock_secure : [ lock : LOCK ] -[ hold, eps_guess via rho ]-> lock : LOCKIDEAL
where
  simulator sim :=
    on out.E.Try y =>
      v <- lock.Try y
      reply out.E.Verdict v
  reduction rho to [ game : LOCK ] :=
    on out.lock.A.Open =>
      game.A.Open
      reply out.lock.A.Opened
    on out.E.Try y =>
      v <- game.E.Try y
      reply out.E.Verdict v

-- The second step, for every distinguisher: the service opens the lock twice per use.
protocol serve where
  assumes lock : LOCKIDEAL
  builds  svc : SERVICE
  converter alice at A :=
    on out.Use =>
      lock.Open
      lock.Open
      reply out.Done

claim serve_secure : [ lock : LOCKIDEAL ] -[ serve, 0 ]-> svc : SERVICE
where
  simulator sim :=
    on out.E.Try y =>
      v <- svc.Probe y
      reply out.E.Verdict v

protocol stack := lock_secure ; serve_secure

claim stack_secure : [ lock : LOCK ] -[ stack ]-> svc : SERVICE

/--
info: strength of stack_secure
  in vcvQueries
    security      b ↦ ?f_eps_guess (2 * b)
    availability  b ↦ 0
    owed          ?bound_eps_guess : ErrBound vcvQueries (eps_guess F) ?f_eps_guess
-/
#guard_msgs in
#strength stack_secure in vcvQueries

/-- `guess`, discharged: the gap within `q` questions (step 2). -/
@[discharges guess] theorem guess_vcv :
    ∀ q, AC.Secure (vcvQueries.cls q) (LOCK F) (AC.Converter.id _) (LOCKIDEAL F) (AC.Converter.id _)
      fun _ => (q : ℝ) / Fintype.card F :=
  lock_vcv F

-- The service opens the lock twice per use, so a budget of `b` at the service is `2 * b` at the lock.
/--
info: strength of stack_secure
  in vcvQueries
    security      b ↦ ↑(2 * b) / ↑(Fintype.card F)
    availability  b ↦ 0
-/
#guard_msgs in
#strength stack_secure in vcvQueries

/--
info: strength of stack_secure
  in vcvQueries
    security      b ↦ ↑(2 * b) / ↑(Fintype.card F)
    availability  b ↦ 0
    at b = 2 ^ 20, Fintype.card = 2 ^ 40: security 2^-19 (19 bits), availability 0: perfect, in floating point
-/
#guard_msgs in
#strength stack_secure in vcvQueries at b := 2 ^ 20, Fintype.card := 2 ^ 40

strength lock_secure in vcvQueries
strength serve_secure in vcvQueries
strength stack_secure in vcvQueries

/-! ## The same composite by hand, with the combinators

`stack_secure.strength` is what the pipeline gives. By hand, `lock_secure.strength` and
`serve_secure.strength` compose through `constructsAgainst_{retarget,seq}_within`, once the overheads
of the converters they absorb are in hand: here taken as hypotheses (the editor finds them from the
`@[overhead]` facts). The composite is the same statement at the same budgets. -/

example (h₁ : lock_secure.statement F) (h₂ : serve_secure.statement F)
    {t ta ts ts' : vcvQueries.Budget → vcvQueries.Budget}
    (hζ : Overhead vcvQueries (AC.Converter.parR _ serve_secure.zeta) t)
    (hρa : Overhead vcvQueries (AC.Converter.parL serve _) ta)
    (hρs : Overhead vcvQueries (AC.Converter.parL serve _) ts)
    (hσ : Overhead vcvQueries (AC.Converter.parR _ ((lock_secure.sim F).comp
      (AC.Converter.relay { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl }))) ts')
    (b : vcvQueries.Budget) :=
  constructsAgainst_seq_within (M := vcvQueries) hρa hρs hσ
    (fun b => constructsAgainst_retarget_within (M := vcvQueries) serve_secure.zeta hζ
      (lock_secure.strength F h₁) b)
    (serve_secure.strength F h₂) b

end ACClassicalTest.Lock
