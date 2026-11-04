/-
# Classical code in the classical model is a `PMF` computation

In the classical model a classical handler is exactly the `PMF` computation its code describes:
`kernel_res_step`, proved once by induction on the code. A proof about a classical specification
therefore never unfolds generated morphisms; it rewrites with this and reasons about Lean functions.
-/
import ACClassical.KlPMF
import ACClassical.ToPMF
import ACLang.Target.Eff.Basic

open CategoryTheory MonoidalCategory AC ACLang

noncomputable section

namespace ACClassical.KlPMF

/-- The values of a list of register types, as an element of the state they make up. In the classical
model the two are the same nested tuple; this is the identity, written by recursion so that it
computes on every concrete list. -/
def ev : (Ts : List (RegTy KlPMF)) → Vals Ts → (ctx (regs Ts) : KlPMF)
  | [], _ => PUnit.unit
  | _ :: Ts, p => ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF))

@[simp] theorem ev_nil (v : Vals ([] : List (RegTy KlPMF))) : ev [] v = PUnit.unit := rfl
@[simp] theorem ev_cons (T : RegTy KlPMF) (Ts : List (RegTy KlPMF)) (p : Vals (T :: Ts)) :
    ev (T :: Ts) p = ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := rfl

/-- The model's uniform draw is the uniform distribution. -/
@[simp] theorem kernel_unif (X : Type) [Fintype X] [Nonempty X] [CanHold KlPMF X] (u : PUnit) :
    kernel (@Uniform.unif KlPMF _ _ _ _ X _ _ _ (CanHold.uniform X)) u = PMF.uniformOfFintype X :=
  rfl

export ACClassical (toPMF toPMF_pure toPMF_pure' toPMF_draw toPMF_bind toPMF_map toPMF_uniform toPMF_lift)

/-- Reading every register of the state, in the classical model: the branch for the values held. -/
theorem kernel_readVals {P : Interface KlPMF} [IsEmpty P.Port] {B : KlPMF} :
    (Ts : List (RegTy KlPMF)) → (k : Vals Ts → Prog P (𝟙_ KlPMF) B) → (v : Vals Ts) →
      kernel (readVals Ts k).close (ev Ts v) = kernel (k v).close PUnit.unit
  | [], k, ⟨⟩ => rfl
  | T :: Ts, k, (x, vs) => by
    simp only [readVals, Prog.close_case, register_case, kernel_caseK, ev_cons]
    simp [PMF.pure_bind, close_precomp, kernel_readVals Ts]

/-- Writing the registers of the state, in the classical model: the values, surely. -/
@[simp] theorem kernel_writeVals : (Ts : List (RegTy KlPMF)) → (v : Vals Ts) →
    kernel (writeVals Ts v) PUnit.unit = PMF.pure (ev Ts v)
  | [], ⟨⟩ => rfl
  | T :: Ts, (x, vs) => by
    simp [writeVals, kernel_writeVals Ts, PMF.pure_bind]

/-- **Compiled classical code, in the classical model, is the computation the code describes.** -/
theorem kernel_toProg {α : Type} {B : KlPMF}
    (c : Eff (CIface.empty (C := KlPMF)) α) (k : α → Prog (CIface.empty (C := KlPMF)).iface (𝟙_ KlPMF) B) :
    kernel (c.toProg (Γ := []) k).close PUnit.unit =
      (toPMF c).bind fun a => kernel (k a).close PUnit.unit := by
  induction c with
  | pure a => simp [PMF.pure_bind]
  | draw X c ih =>
    simp only [Eff.toProg, sampleAt, toPMF_draw]
    simp [close_precomp, intro, caseAt, split, join, appendIso, PMF.bind_bind, PMF.pure_bind, ih]
    rfl
  | ask i _ _ => exact i.elim

/-- **A classical resource's step, in the classical model**: run the handler's code on the question
and the state's values. -/
theorem kernel_res_step {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (j : O.Port) (q : O.Q j) (v : Vals Ts) :
    kernel ((CIface.Handler.res init h).step j) ((q, ev Ts v) : (_ ⊗ _ : KlPMF)) =
      (toPMF (h j q v)).bind fun p => PMF.pure ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := by
  have := kernel_readVals (RegTy.of (O.Q j) :: Ts)
    (fun qv => (h j qv.1 qv.2).toProg (Γ := []) fun av =>
      .ret (writeVals (RegTy.of (O.A j) :: Ts) av)) (q, v)
  simp only [CIface.Handler.res, CIface.Handler.answer] at this ⊢
  rw [ev_cons] at this
  rw [this, kernel_toProg]
  simp

/-- **A classical resource's preparation, in the classical model.** -/
theorem kernel_res_init {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    kernel (CIface.Handler.res init h).init PUnit.unit = (toPMF init).map (ev Ts) := by
  simp only [CIface.Handler.res]
  rw [kernel_toProg]
  simp [PMF.map, Function.comp_def]

end ACClassical.KlPMF
