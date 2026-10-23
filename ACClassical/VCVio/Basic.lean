/-
# VCVio programs, run in the classical model

A distinguisher of the classical model can be *written* as a VCVio program, and a budget is a bound
on how it is written (`ACClassical.VCVio.Cost`). This file says what such a program does in the
model: run against any resource, it is a `PMF` computation.

* The questions of an interface `P` are VCVio queries (`qspec P`): one index per port and question
  asked there, answered in the port's answer type. In the classical model every object is a type,
  so every interface is one: nothing has to be *presented* (AC_DSL's `Pres` is not needed).
* A program asking `P` flips coins (`unifSpec`) and asks queries: `VProg P β`.
* `runV R oa s` runs it against the resource `R` from state `s`: a coin is a uniform draw, a query
  is a step of `R`. `accept W D` is the probability that `D` says `true` against the world `W`.
* A coin program's distribution `toPMF` is VCVio's own measure semantics (`evalDist_singleton`),
  so VCVio's bounds, stated with `Pr[…]`, speak about the same numbers.
-/
import ACClassical.KlPMF
import VCVio.OracleComp.ProbComp
import VCVio.OracleComp.Coercions.Add
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.Constructions.UniformFinMeasure
import VCVio.EvalDist.Monad.Basic

open OracleSpec OracleComp CategoryTheory MonoidalCategory AC

noncomputable section

namespace ACClassical.VCVio

open KlPMF

/-! ## Coin programs -/

/-- The distribution of a coin program: each coin is a uniform draw. -/
def toPMF {α : Type} (oa : ProbComp α) : PMF α :=
  OracleComp.construct (C := fun _ => PMF α) PMF.pure
    (fun n _ r => (PMF.uniformOfFintype (Fin (n + 1))).bind r) oa

@[simp] theorem toPMF_pure {α : Type} (x : α) : toPMF (pure x : ProbComp α) = PMF.pure x := rfl

@[simp] theorem toPMF_query_bind {α : Type} (n : ℕ) (k : Fin (n + 1) → ProbComp α) :
    toPMF (liftM (unifSpec.query n) >>= k) =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun u => toPMF (k u) := rfl

@[simp] theorem toPMF_bind {α β : Type} (oa : ProbComp α) (f : α → ProbComp β) :
    toPMF (oa >>= f) = (toPMF oa).bind fun a => toPMF (f a) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n k ih =>
    rw [bind_assoc]
    erw [toPMF_query_bind, toPMF_query_bind]
    simp [ih]

@[simp] theorem toPMF_map {α β : Type} (oa : ProbComp α) (f : α → β) :
    toPMF (f <$> oa) = (toPMF oa).map f := by
  rw [map_eq_bind_pure_comp, toPMF_bind]
  simp [PMF.map, Function.comp_def]

/-- **The bridge to VCVio's semantics.** A coin program's measure is its distribution. -/
theorem evalDist_singleton {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (oa : ProbComp α) (a : α) : 𝒟[oa] {a} = toPMF oa a := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    rcases eq_or_ne a x with rfl | h
    · simp
    · rw [evalDist_pure, MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton a),
        Set.indicator_of_notMem (by simpa using h.symm), toPMF_pure, PMF.pure_apply_of_ne _ _ h]
  | query_bind n k ih =>
    rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply (measurableSet_singleton a)
      Measurable.of_discrete.aemeasurable]
    simp_rw [ih]
    erw [ProbComp.lintegral_evalDist_uniformFin, toPMF_query_bind]
    rw [PMF.bind_apply, tsum_fintype]
    simp [PMF.uniformOfFintype_apply, ENNReal.div_eq_inv_mul, Finset.mul_sum]

/-! ## Programs asking an interface -/

variable {P : Interface KlPMF}

/-- **The queries of an interface**: one index per port and question asked there, answered in the
port's answer type. -/
@[reducible] def qspec (P : Interface KlPMF) : OracleSpec (Σ i : P.Port, (P.In i : Type)) :=
  fun x => (P.Out x.1 : Type)

/-- A program asking `P`: it flips coins and asks `P`'s questions. -/
abbrev VProg (P : Interface KlPMF) (β : Type) := OracleComp (unifSpec + qspec P) β

/-- Which of a program's queries are questions to the interface, not coins: what a budget counts. -/
def isAsk : (unifSpec + qspec P).Domain → Prop := fun t => t.isRight

instance : DecidablePred (isAsk (P := P)) := fun t => inferInstanceAs (Decidable (t.isRight = true))

@[simp] theorem isAsk_inl (n : ℕ) : ¬ isAsk (P := P) (.inl n) := by simp [isAsk]
@[simp] theorem isAsk_inr (x : Σ i : P.Port, (P.In i : Type)) : isAsk (P := P) (.inr x) := by
  simp [isAsk]

/-- Flip a coin. -/
abbrev coinQ (n : ℕ) : VProg P (Fin (n + 1)) := liftM ((unifSpec + qspec P).query (.inl n))

/-- Ask `q` at port `i`. -/
abbrev askQ (i : P.Port) (q : (P.In i : Type)) : VProg P (P.Out i : Type) :=
  liftM ((unifSpec + qspec P).query (.inr ⟨i, q⟩))

/-! ## Running a program against a resource -/

/-- **A program, run against a resource** from a given state: a coin is a uniform draw, a question
is a step of the resource. -/
def runV (R : Resource P) {β : Type} (oa : VProg P β) : R.State → PMF (β × R.State) :=
  OracleComp.construct (C := fun _ => R.State → PMF (β × R.State))
    (fun b s => PMF.pure (b, s))
    (fun t _ r s => match t, r with
      | .inl n, r => (PMF.uniformOfFintype (Fin (n + 1))).bind fun u => r u s
      | .inr x, r => (kernel (R.step x.1) ((x.2, s) : (_ ⊗ _ : KlPMF))).bind fun p => r p.1 p.2)
    oa

variable (R : Resource P)

@[simp] theorem runV_pure {β : Type} (b : β) (s : R.State) :
    runV R (pure b : VProg P β) s = PMF.pure (b, s) := rfl

@[simp] theorem runV_coin {β : Type} (n : ℕ) (k : Fin (n + 1) → VProg P β) (s : R.State) :
    runV R (coinQ n >>= k) s = (PMF.uniformOfFintype (Fin (n + 1))).bind fun u => runV R (k u) s :=
  rfl

@[simp] theorem runV_ask {β : Type} (i : P.Port) (q : (P.In i : Type))
    (k : (P.Out i).carrier → VProg P β) (s : R.State) :
    runV R (askQ i q >>= k) s =
      (kernel (R.step i) ((q, s) : (_ ⊗ _ : KlPMF))).bind fun p => runV R (k p.1) p.2 :=
  rfl

@[simp] theorem runV_bind {β γ : Type} (oa : VProg P β) (f : β → VProg P γ) (s : R.State) :
    runV R (oa >>= f) s = (runV R oa s).bind fun p => runV R (f p.1) p.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => simp
  | query_bind t k ih =>
    rw [bind_assoc]
    rcases t with n | x
    · erw [runV_coin, runV_coin]; simp [ih, PMF.bind_bind]
    · erw [runV_ask, runV_ask]; simp [ih, PMF.bind_bind]

@[simp] theorem runV_map {β γ : Type} (f : β → γ) (oa : VProg P β) (s : R.State) :
    runV R (f <$> oa) s = (runV R oa s).map fun p => (f p.1, p.2) := by
  rw [map_eq_bind_pure_comp, runV_bind]
  simp [PMF.map, Function.comp_def]

@[simp] theorem runV_coinQ (n : ℕ) (s : R.State) :
    runV R (coinQ n : VProg P _) s = (PMF.uniformOfFintype (Fin (n + 1))).map fun u => (u, s) := by
  simpa [PMF.map, Function.comp_def] using runV_coin R n (fun u => (pure u : VProg P _)) s

@[simp] theorem runV_askQ (i : P.Port) (q : (P.In i : Type)) (s : R.State) :
    runV R (askQ i q) s = kernel (R.step i) ((q, s) : (_ ⊗ _ : KlPMF)) := by
  simpa [PMF.bind_pure] using runV_ask R i q (fun a => (pure a : VProg P _)) s

/-- A coin program, lifted, leaves the resource alone. -/
theorem runV_liftComp {β : Type} (oa : ProbComp β) (s : R.State) :
    runV R (liftComp oa (unifSpec + qspec P)) s = (toPMF oa).map fun b => (b, s) := by
  induction oa using OracleComp.inductionOn with
  | pure b => simp [PMF.pure_map]
  | query_bind n k ih =>
    have : liftComp (liftM (unifSpec.query n) >>= k) (unifSpec + qspec P) =
        coinQ n >>= fun u => liftComp (k u) (unifSpec + qspec P) := by
      simp; rfl
    rw [this, runV_coin, toPMF_query_bind, PMF.map_bind]
    exact congrArg _ (funext ih)

/-- **The probability that `D` accepts the resource `R`**: prepare it, run `D` against it. -/
def acceptR (R : Resource P) (D : VProg P Bool) : ℝ :=
  ((kernel R.init PUnit.unit).bind fun s => (runV R D s).map Prod.fst) true |>.toReal

/-- **The probability that `D` accepts the world `W`.** -/
def accept (W : Converter (Interface.empty (C := KlPMF)) P) (D : VProg P Bool) : ℝ :=
  acceptR W.toRes D

end ACClassical.VCVio
