/-
# Couplings of classical resources

Two classical resources on one face are equivalent when a kernel from one's state to the other's
commutes with their preparations and every step: an equation between the `PMF` computations their
handlers' code describes — Lean functions, stated port by port. Up to a normaliser `ν` (a kernel
that makes a state reachable, as `Resource.HomOn`), the steps need commute only from normal states.

With `fuse_q` (ac-helpers), which turns the ideal and the real world of a claim into two classical
resources on one face, this is a claim's security proof: the coupling, and its equations.
-/
import ACClassical.Run
import ACHelpers.Core.Unfold

open CategoryTheory MonoidalCategory AC ACLang

noncomputable section

namespace ACClassical.KlPMF

variable {O : CIface KlPMF} {Ts Ts' : List (RegTy KlPMF)}

@[simp] theorem unev_ev : (Ts : List (RegTy KlPMF)) → (v : Vals Ts) → unev Ts (ev Ts v) = v
  | [], ⟨⟩ => rfl
  | _ :: Ts, (x, v) => by simp [unev, ev, unev_ev Ts v]

/-- A kernel on states, as a morphism between the registers holding them. -/
def stateK (κ : Vals Ts → PMF (Vals Ts')) : (ctx (regs Ts) : KlPMF) ⟶ ctx (regs Ts') :=
  ofKernel fun x => (κ (unev Ts x)).map (ev Ts')

/-- A classical handler's answer, closed, from a state of values. -/
theorem kernel_answer_close (i : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (j : O.Port) (q : O.Q j) (v : Vals Ts) :
    kernel (h.answer j).close ((q, ev Ts v) : (_ ⊗ _ : KlPMF)) =
      (toPMF (h j q v)).bind fun p => PMF.pure ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) :=
  kernel_res_step i h j q v

/-- Preparing a classical resource's state, in the classical model. -/
theorem kernel_init_close (i : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) :
    kernel (i.toProg (Γ := []) fun v => Prog.ret (writeVals Ts v)).close PUnit.unit =
      (toPMF i).map (ev Ts) := by
  rw [kernel_toProg]; simp [PMF.map, Function.comp_def]

/-- **A coupling up to a normaliser**: two classical resources are equivalent when the kernel `κ`
commutes with preparation and with every step taken from a state `ν` normalised. -/
theorem res_equiv_of_coupling (i : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (i' : Eff (CIface.empty (C := KlPMF)) (Vals Ts'))
    (h' : CIface.Handler CIface.empty O Ts') (ν : Vals Ts → PMF (Vals Ts)) (κ : Vals Ts → PMF (Vals Ts'))
    (init_ν : (toPMF i).bind ν = toPMF i)
    (step_ν : ∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (ν p.2).map (p.1, ·)) =
      (ν v).bind fun w => toPMF (h j q w))
    (init : (toPMF i).bind κ = toPMF i')
    (step : ∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (κ p.2).map (p.1, ·)) =
      ((ν v).bind κ).bind fun w => toPMF (h' j q w)) :
    (h.res i).toConv ≈ (h'.res i').toConv :=
  equiv_of_homOn (Resource.toConv_toRes _) (Resource.toConv_toRes _)
    { I := stateK ν
      h := stateK κ
      init_I := hom_ext fun u => by
        cases u
        simp only [stateK, kernel_comp, kernel_ofKernel, kernel_init_close, PMF.bind_map,
          Function.comp_def, unev_ev]
        rw [← PMF.map_bind, init_ν]
      step_I := fun j => hom_ext fun ⟨q, x⟩ => by
        obtain ⟨v, rfl⟩ : ∃ v, x = ev Ts v := ⟨unev Ts x, (ev_unev Ts x).symm⟩
        have := congrArg (PMF.map fun p => ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF))) (step_ν j q v)
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at this
        simpa [stateK, PMF.bind_map, Function.comp_def, kernel_answer_close i, PMF.map] using this
      init := hom_ext fun u => by
        cases u
        simp only [stateK, kernel_comp, kernel_ofKernel, kernel_init_close, PMF.bind_map, Function.comp_def,
          unev_ev]
        rw [← PMF.map_bind, init]
      step := fun j => hom_ext fun ⟨q, x⟩ => by
        obtain ⟨v, rfl⟩ : ∃ v, x = ev Ts v := ⟨unev Ts x, (ev_unev Ts x).symm⟩
        have := congrArg (PMF.map fun p => ((p.1, ev Ts' p.2) : (_ ⊗ _ : KlPMF))) (step j q v)
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at this
        simpa [stateK, PMF.bind_map, Function.comp_def, kernel_answer_close i, kernel_answer_close i',
          PMF.map] using this }

end ACClassical.KlPMF
