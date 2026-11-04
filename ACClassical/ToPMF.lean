/-
# Classical code is a `PMF` computation, in any model

Classical code that asks nothing (`Eff (CIface.empty)`) draws uniformly and returns a value: that is a
probability distribution, whatever the model it is compiled in. `toPMF` says so once, for every model
with classical data. A model whose classical part *reads* as these distributions (`ClassicalKernels`) —
the classical model, where a resource's step is the `PMF` computation of its handler, and the quantum
model, where it is the channel of that kernel — is one where a classical resource's equivalence is proved
by a coupling (`res_equiv_of_coupling`), and the tactics of `ACClassical.Coupling` serve it.
-/
import ACLang.Target.Eff.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

universe v u

namespace ACClassical

open CategoryTheory MonoidalCategory AC ACLang

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
  [Classical C]

/-- Classical code that asks nothing, as the `PMF` computation it is: a draw is the uniform
distribution. -/
def toPMF {α : Type} : Eff (CIface.empty (C := C)) α → PMF α
  | .pure a => PMF.pure a
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k => (PMF.uniformOfFintype X).bind fun x => toPMF (k x)
  | .ask i _ _ => i.elim

@[simp] theorem toPMF_pure {α : Type} (a : α) :
    toPMF (Eff.pure a : Eff (CIface.empty (C := C)) α) = PMF.pure a := rfl

@[simp] theorem toPMF_pure' {α : Type} (a : α) :
    toPMF (pure a : Eff (CIface.empty (C := C)) α) = PMF.pure a := rfl

@[simp] theorem toPMF_draw {α : Type} (X : Type) [Fintype X] [Nonempty X] [CanHold C X]
    (k : X → Eff (CIface.empty (C := C)) α) :
    toPMF (.draw X k) = (PMF.uniformOfFintype X).bind fun x => toPMF (k x) := rfl

@[simp] theorem toPMF_bind {α β : Type} (c : Eff (CIface.empty (C := C)) α)
    (f : α → Eff (CIface.empty (C := C)) β) :
    toPMF (c >>= f) = (toPMF c).bind fun a => toPMF (f a) := by
  induction c with
  | pure a => simp [PMF.pure_bind]
  | draw X k ih => simp only [Eff.draw_bind, toPMF_draw, ih, PMF.bind_bind]
  | ask i _ _ => exact i.elim

@[simp] theorem toPMF_map {α β : Type} (f : α → β) (c : Eff (CIface.empty (C := C)) α) :
    toPMF (f <$> c) = (toPMF c).map f := by
  rw [← bind_pure_comp, toPMF_bind]
  simp [PMF.map, Function.comp_def]

@[simp] theorem toPMF_uniform (X : Type) [Fintype X] [Nonempty X] [CanHold C X] :
    toPMF (Eff.uniform (I := CIface.empty) X : Eff (CIface.empty (C := C)) X) =
      PMF.uniformOfFintype X := by
  simp [Eff.uniform, PMF.bind_pure]

/-- Code asking nothing, lifted to code asking nothing, is the same computation. -/
@[simp] theorem toPMF_lift {α : Type} (c : Eff (CIface.empty (C := C)) α) :
    toPMF (Eff.lift (I := CIface.empty) c) = toPMF c := by
  induction c with
  | pure a => rfl
  | draw X k ih => simp only [Eff.lift, toPMF_draw, ih]
  | ask i _ _ => exact i.elim

variable (C) in
/-- **A model whose classical resources read as kernels**: two classical resources are equivalent when a
kernel from one's state to the other's commutes with their preparations and, from normalised states,
with every step. The hypotheses are `PMF` computations of the handlers' code; the model proves that
they suffice. -/
class ClassicalKernels where
  /-- A coupling up to a normaliser `ν`. -/
  coupling : ∀ {O : CIface C} {Ts Ts' : List (RegTy C)}
    (i : Eff (CIface.empty (C := C)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (i' : Eff (CIface.empty (C := C)) (Vals Ts')) (h' : CIface.Handler CIface.empty O Ts')
    (ν : Vals Ts → PMF (Vals Ts)) (κ : Vals Ts → PMF (Vals Ts')),
    (toPMF i).bind ν = toPMF i →
    (∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (ν p.2).map (p.1, ·)) =
      (ν v).bind fun w => toPMF (h j q w)) →
    (toPMF i).bind κ = toPMF i' →
    (∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (κ p.2).map (p.1, ·)) =
      ((ν v).bind κ).bind fun w => toPMF (h' j q w)) →
    (h.res i).toConv ≈ (h'.res i').toConv

variable [ClassicalKernels C] {O : CIface C} {Ts Ts' : List (RegTy C)}

/-- **A coupling up to a normaliser**: two classical resources are equivalent when the kernel `κ`
commutes with preparation and with every step taken from a state `ν` normalised. -/
theorem res_equiv_of_coupling (i : Eff (CIface.empty (C := C)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (i' : Eff (CIface.empty (C := C)) (Vals Ts'))
    (h' : CIface.Handler CIface.empty O Ts') (ν : Vals Ts → PMF (Vals Ts))
    (κ : Vals Ts → PMF (Vals Ts'))
    (init_ν : (toPMF i).bind ν = toPMF i)
    (step_ν : ∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (ν p.2).map (p.1, ·)) =
      (ν v).bind fun w => toPMF (h j q w))
    (init : (toPMF i).bind κ = toPMF i')
    (step : ∀ j q v, (ν v).bind (fun w => (toPMF (h j q w)).bind fun p => (κ p.2).map (p.1, ·)) =
      ((ν v).bind κ).bind fun w => toPMF (h' j q w)) :
    (h.res i).toConv ≈ (h'.res i').toConv :=
  ClassicalKernels.coupling i h i' h' ν κ init_ν step_ν init step

/-- **A coupling**: two classical resources are equivalent when the kernel `κ` commutes with their
preparations and their steps. -/
theorem res_equiv_of_coupling' (i : Eff (CIface.empty (C := C)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (i' : Eff (CIface.empty (C := C)) (Vals Ts'))
    (h' : CIface.Handler CIface.empty O Ts') (κ : Vals Ts → PMF (Vals Ts'))
    (init : (toPMF i).bind κ = toPMF i')
    (step : ∀ j q v, (toPMF (h j q v)).bind (fun p => (κ p.2).map (p.1, ·)) =
      (κ v).bind fun w => toPMF (h' j q w)) :
    (h.res i).toConv ≈ (h'.res i').toConv :=
  res_equiv_of_coupling i h i' h' PMF.pure κ (PMF.bind_pure _)
    (fun j q v => by simp [PMF.map, Function.comp_def]) init fun j q v => by simpa using step j q v

end

end ACClassical
