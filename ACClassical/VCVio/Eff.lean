/-
# Classical code is VCVio code

ac-lang's classical code (`Eff`: uniform draws and questions) is a VCVio program (`Eff.toV`): a
draw from `X` is one coin over `Fin |X|`, carried to `X` by an equivalence; a question is a query.
**Run against any resource, the program is the code** (`runV_toV`), and it asks what the code asks
(`isQueryBoundP_toV`). Code asking nothing is a coin program (`Eff.toP`) with the same distribution
(`toPMF_toP`).

So every converter ac-lang generates is presented by VCVio code (`presConv`), and so is every
resource (`presRes`): their answers are their handlers' code, run.
-/
import ACClassical.VCVio.Absorb
import ACClassical.Run
import ACLang.Target.Cost.Queries

open OracleSpec OracleComp CategoryTheory MonoidalCategory AC ACLang

noncomputable section

namespace ACClassical.VCVio

open KlPMF

/-- A finite type, as the outcomes of one coin. -/
def drawEquiv (X : Type) [Fintype X] [Nonempty X] : Fin (Fintype.card X - 1 + 1) ≃ X :=
  (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin X).symm

variable {I : CIface KlPMF}

/-- **Classical code, as a VCVio program**: a draw is one coin, a question a query. -/
def Eff.toV {α : Type} : Eff I α → VProg I.iface α
  | .pure a => pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k =>
      coinQ (Fintype.card X - 1) >>= fun u => Eff.toV (k (drawEquiv X u))
  | .ask i q k => askQ (P := I.iface) i q >>= fun a => Eff.toV (k a)

/-- **Run against a resource, the program is the code.** -/
theorem runV_toV (R : Resource I.iface) {α : Type} (c : Eff I α) (s : R.State) :
    runV R (Eff.toV c) s = runE R c s := by
  induction c generalizing s with
  | pure a => rfl
  | draw X k ih =>
    simp only [Eff.toV, runE]
    erw [runV_coin]
    simp only [ih]
    exact bind_uniform_equiv (drawEquiv X) (fun x => runE R (k x) s)
  | ask i q k ih =>
    simp only [Eff.toV, runE]
    erw [runV_ask]
    simp only [ih]

/-- **The program asks what the code asks.** -/
theorem isQueryBoundP_toV {α : Type} (c : Eff I α) {n : ℕ} (h : c.Asks n) :
    (Eff.toV c).IsQueryBoundP isAsk n := by
  induction c generalizing n with
  | pure a => trivial
  | draw X k ih =>
    simp only [Eff.toV]
    erw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (isAsk_inl _), fun u => by simpa [isAsk] using ih _ (h _)⟩
  | ask i q k ih =>
    simp only [Eff.toV]
    erw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr h.1, fun a => by simpa [isAsk] using ih a (h.2 a)⟩

/-- **Code asking nothing, as a coin program.** -/
def Eff.toP {α : Type} : Eff (CIface.empty (C := KlPMF)) α → ProbComp α
  | .pure a => pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k =>
      liftM (unifSpec.query (Fintype.card X - 1)) >>= fun u => Eff.toP (k (drawEquiv X u))
  | .ask i _ _ => i.elim

/-- The coin program has the code's distribution. -/
theorem toPMF_toP {α : Type} (c : Eff (CIface.empty (C := KlPMF)) α) :
    toPMF (Eff.toP c) = KlPMF.toPMF c := by
  induction c with
  | pure a => rfl
  | draw X k ih =>
    simp only [Eff.toP, KlPMF.toPMF_draw]
    erw [toPMF_query_bind]
    simp only [ih]
    exact bind_uniform_equiv (drawEquiv X) (fun x => KlPMF.toPMF (k x))
  | ask i _ _ => exact i.elim

/-! ## Generated systems are presented by their code -/

variable {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}

/-- **A generated converter, presented by its code**: its state is the values of its registers, its
answers its handler's code. -/
def presConv (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler I O Ts) :
    Pres (h.conv init) where
  τ := Vals Ts
  enc := ev Ts
  init := Eff.toP init
  impl j q v := Eff.toV (h j q v)
  init_eq := by
    show kernel (CIface.Handler.conv init h).init PUnit.unit = _
    simp only [CIface.Handler.conv, close_init, kernel_ofKernel, toPMF_toP]
  run_eq R j q v s := by
    show kernel (run R (h.answer j)) _ = _
    rw [kernel_run_answer, runV_toV]
    rfl

/-- **A generated resource, presented by its code**: it asks nothing, so its code is coins only. -/
def presRes (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) : Pres (CIface.Handler.res init h).toConv where
  τ := Vals Ts
  enc := ev Ts
  init := Eff.toP init
  impl j q v := liftComp (Eff.toP (h j q v)) _
  init_eq := by
    show kernel (CIface.Handler.res init h).init PUnit.unit = _
    rw [kernel_res_init, toPMF_toP]
  run_eq R j q v s := by
    show kernel (run R (.ret ((CIface.Handler.res init h).step j))) _ = _
    rw [run_ret, kernel_whiskerRight, kernel_res_step, runV_liftComp, toPMF_toP]
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
    rfl

end ACClassical.VCVio
