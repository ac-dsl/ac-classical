/-
# Absorbing a converter into a VCVio program

A converter of the classical model is **presented** by VCVio code (`Pres`) when its state is
prepared by a coin program and each of its answers, run against any resource, is a VCVio program
run against it. Generated converters are (`ACClassical.VCVio.Eff`), and so are relays and the
identity.

Absorbing a presented converter `α` into a program `D` gives a program, `glue p D`: `α`'s code
substituted for `D`'s questions, its state threaded through. **It accepts every world as `D` accepts
the world with `α` stacked on it** (`accept_glue`): absorbing commutes with writing in VCVio. And it
asks at most `k` questions per question of `D`, if `α`'s code asks at most `k` (`glue_isQueryBoundP`).
These two facts make the budget classes closed under the absorptions the core's composition
theorems perform (`ACClassical.VCVio.Cost`).
-/
import ACClassical.VCVio.Denotation

open OracleSpec OracleComp CategoryTheory MonoidalCategory AC

noncomputable section

namespace ACClassical.VCVio

open KlPMF

variable {P Q : Interface KlPMF}

/-- **A presentation of `α` by VCVio code**: its state is `enc` of a value of `τ`, prepared by the coin
program `init`, and its answer at `j` to `q` from `enc t`, run against any resource, is `impl j q t`
run against it. -/
structure Pres (α : Converter P Q) where
  /-- The values of the state. -/
  τ : Type
  /-- The state they stand for. -/
  enc : τ → α.State
  /-- The preparation. -/
  init : ProbComp τ
  /-- The answers. -/
  impl : (j : Q.Port) → (Q.In j).carrier → τ → VProg P ((Q.Out j).carrier × τ)
  init_eq : kernel α.init PUnit.unit = (toPMF init).map enc
  run_eq : ∀ (R : Resource P) (j : Q.Port) (q : (Q.In j : Type)) (t : τ) (s : R.State),
    kernel (run R (α.answer j)) ((((q, enc t) : (_ ⊗ _ : KlPMF)), s) : (_ ⊗ _ : KlPMF)) =
      (runV R (impl j q t) s).map fun p =>
        ((((p.1.1, enc p.1.2) : (_ ⊗ _ : KlPMF))), p.2)

/-- **`α` is presented by code asking at most `k` questions** per question it answers. -/
def PresWithin (α : Converter P Q) (k : ℕ) : Prop :=
  ∃ p : Pres α, ∀ j q t, (p.impl j q t).IsQueryBoundP isAsk k

variable {α : Converter P Q} (p : Pres α)

/-- `D` with `α`'s code substituted for its questions, from the state `t`. -/
def glueRun {β : Type} (D : VProg Q β) : p.τ → VProg P (β × p.τ) :=
  OracleComp.construct (C := fun _ => p.τ → VProg P (β × p.τ))
    (fun b t => pure (b, t))
    (fun x _ r t => match x, r with
      | .inl n, r => coinQ n >>= fun u => r u t
      | .inr y, r => p.impl y.1 y.2 t >>= fun a => r a.1 a.2)
    D

/-- **`α`, absorbed into `D`**: prepare `α`'s state, then run `D` with `α`'s code for its questions. -/
def glue {β : Type} (D : VProg Q β) : VProg P β :=
  liftComp p.init (unifSpec + qspec P) >>= fun t => Prod.fst <$> glueRun p D t

@[simp] theorem glueRun_pure {β : Type} (b : β) (t : p.τ) :
    glueRun p (pure b : VProg Q β) t = pure (b, t) := rfl

@[simp] theorem glueRun_coin {β : Type} (n : ℕ) (k : Fin (n + 1) → VProg Q β) (t : p.τ) :
    glueRun p (coinQ n >>= k) t = coinQ n >>= fun u => glueRun p (k u) t := rfl

@[simp] theorem glueRun_ask {β : Type} (j : Q.Port) (q : (Q.In j : Type))
    (k : (Q.Out j).carrier → VProg Q β) (t : p.τ) :
    glueRun p (askQ j q >>= k) t = p.impl j q t >>= fun a => glueRun p (k a.1) a.2 := rfl

/-- **Absorption, for runs.** Running `D` against `α` attached to `R` is running `D` with `α`'s code
substituted against `R`. -/
theorem runV_attach (R : Resource P) {β : Type} (D : VProg Q β) (t : p.τ) (s : R.State) :
    runV (attach α R) D ((p.enc t, s) : (_ ⊗ _ : KlPMF)) =
      (runV R (glueRun p D t) s).map fun x => (x.1.1, ((p.enc x.1.2, x.2) : (_ ⊗ _ : KlPMF))) := by
  induction D using OracleComp.inductionOn generalizing t s with
  | pure b => simp [PMF.pure_map]
  | query_bind x k ih =>
    rcases x with n | ⟨j, q⟩
    · erw [runV_coin, glueRun_coin, runV_coin]
      simp only [PMF.map_bind, ih]
    · erw [runV_ask, glueRun_ask, runV_bind]
      simp only [kernel_comp, kernel_associator_inv, kernel_associator_hom, PMF.pure_bind,
        PMF.bind_bind, PMF.map_bind]
      erw [p.run_eq R j q t s]
      simp only [PMF.bind_map, Function.comp_def]
      exact congrArg _ (funext fun y => ih y.1.1 y.1.2 y.2)

/-- **Absorbing commutes with writing in VCVio**: `glue p D` accepts every world as `D` accepts the
world with `α` stacked on it. -/
theorem accept_glue (W : Converter (Interface.empty (C := KlPMF)) P) (D : VProg Q Bool) :
    accept (W.comp α) D = accept W (glue p D) := by
  rw [accept, accept, toRes_comp, acceptR, acceptR]
  refine congrArg (fun q : PMF Bool => (q true).toReal) ?_
  simp only [kernel_comp', kernel_whiskerLeft', kernel_whiskerRight', kernel_leftUnitor_inv,
    PMF.pure_bind, PMF.bind_bind, glue, runV_bind, runV_liftComp, p.init_eq]
  refine congrArg _ (funext fun s => ?_)
  simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, runV_map, PMF.map_comp]
  refine congrArg _ (funext fun t => ?_)
  rw [runV_attach, PMF.map_comp]
  rfl

/-- A coin program, lifted, asks nothing. -/
theorem isQueryBoundP_liftComp {β : Type} (oa : ProbComp β) (n : ℕ) :
    (liftComp oa (unifSpec + qspec P)).IsQueryBoundP isAsk n := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind m k ih =>
    have : liftComp (liftM (unifSpec.query m) >>= k) (unifSpec + qspec P) =
        coinQ m >>= fun u => liftComp (k u) (unifSpec + qspec P) := by
      simp; rfl
    rw [this]
    erw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (isAsk_inl m), fun u => by simpa using ih u⟩

/-- **Absorption multiplies questions**: if `α`'s code asks at most `k` per question and `D` at most
`n`, the absorbed program asks at most `k * n`. -/
theorem glueRun_isQueryBoundP {k : ℕ} (hk : ∀ j q t, (p.impl j q t).IsQueryBoundP isAsk k)
    {β : Type} (D : VProg Q β) {n : ℕ} (hD : D.IsQueryBoundP isAsk n) (t : p.τ) :
    (glueRun p D t).IsQueryBoundP isAsk (k * n) := by
  induction D using OracleComp.inductionOn generalizing n t with
  | pure b => simp
  | query_bind x r ih =>
    rcases x with m | ⟨j, q⟩
    · erw [isQueryBoundP_query_bind_iff] at hD
      erw [glueRun_coin, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (isAsk_inl m), fun u => by simpa using ih u (by simpa using hD.2 u) t⟩
    · erw [isQueryBoundP_query_bind_iff] at hD
      erw [glueRun_ask]
      have hn : 0 < n := hD.1.resolve_left (by simp)
      refine (isQueryBoundP_bind (hk j q t) (m := k * (n - 1)) fun a _ =>
        ih a.1 (by simpa using hD.2 a.1) a.2).mono ?_
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.mul_succ, Nat.add_comm]

/-- The queries of a program are coins, or questions at ports satisfying `S`. -/
def onPorts (S : Q.Port → Prop) : (unifSpec + qspec Q).Domain → Prop
  | .inl _ => True
  | .inr y => S y.1

/-- **Absorption, for a program asking at some ports only**: only those ports' code need be bounded. -/
theorem glueRun_isQueryBoundP_on {S : Q.Port → Prop} {k : ℕ}
    (hk : ∀ j q t, S j → (p.impl j q t).IsQueryBoundP isAsk k)
    {β : Type} (D : VProg Q β) (hS : AllQueriesSatisfy D (onPorts S)) {n : ℕ}
    (hD : D.IsQueryBoundP isAsk n) (t : p.τ) :
    (glueRun p D t).IsQueryBoundP isAsk (k * n) := by
  induction D using OracleComp.inductionOn generalizing n t with
  | pure b => simp
  | query_bind x r ih =>
    rcases x with m | ⟨j, q⟩
    · erw [isQueryBoundP_query_bind_iff] at hD
      erw [allQueriesSatisfy_query_bind_iff] at hS
      erw [glueRun_coin, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (isAsk_inl m), fun u => by simpa using ih u (hS.2 u) (by simpa using hD.2 u) t⟩
    · erw [isQueryBoundP_query_bind_iff] at hD
      erw [allQueriesSatisfy_query_bind_iff] at hS
      erw [glueRun_ask]
      have hn : 0 < n := hD.1.resolve_left (by simp)
      refine (isQueryBoundP_bind (hk j q t hS.1) (m := k * (n - 1)) fun a _ =>
        ih a.1 (hS.2 a.1) (by simpa using hD.2 a.1) a.2).mono ?_
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.mul_succ, Nat.add_comm]

theorem glue_isQueryBoundP {k : ℕ} (hk : ∀ j q t, (p.impl j q t).IsQueryBoundP isAsk k)
    {β : Type} (D : VProg Q β) {n : ℕ} (hD : D.IsQueryBoundP isAsk n) :
    (glue p D).IsQueryBoundP isAsk (k * n) := by
  refine (isQueryBoundP_bind (isQueryBoundP_liftComp p.init 0) (m := k * n) fun t _ => ?_).mono
    (by simp)
  rw [isQueryBoundP_map_iff]
  exact glueRun_isQueryBoundP p hk D hD t

end ACClassical.VCVio
