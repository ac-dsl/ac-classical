/-
# VCVio programs are distinguishers

Every VCVio program asking `P` denotes a program of the core (`denProg`): a coin is a `case` on a
uniform draw, a question a `call` followed by a `case` on its answer. A program ending in a verdict
denotes a distinguisher (`denDist`), and **it accepts each world as the program does when run
against the world** (`obs_denDist`). So the budget classes of `ACClassical.VCVio.Cost`, defined by
how the programs they contain run, contain every bounded program's denotation: they are not empty.
-/
import ACClassical.VCVio.Basic

open OracleSpec OracleComp CategoryTheory MonoidalCategory AC

noncomputable section

namespace ACClassical.VCVio

open KlPMF

variable {P : Interface KlPMF}

/-- Draw a coin into a register between two empty contexts. -/
def coin (n : ℕ) : 𝟙_ KlPMF ⟶ 𝟙_ KlPMF ⊗ (reg KlPMF (Fin (n + 1)) ⊗ 𝟙_ KlPMF) :=
  ofKernel fun _ => (PMF.uniformOfFintype (Fin (n + 1))).bind fun u =>
    PMF.pure (PUnit.unit, (u, PUnit.unit))

/-- An answer, put into a register between two empty contexts. -/
def load (X : KlPMF) : 𝟙_ KlPMF ⊗ X ⟶ 𝟙_ KlPMF ⊗ (reg KlPMF X.carrier ⊗ 𝟙_ KlPMF) :=
  det fun p => (PUnit.unit, (p.2, PUnit.unit))

/-- **A program's denotation.** A coin is a `case` on a uniform draw; a question is a `call`, then a
`case` on its answer. -/
def denProg {β : Type} (oa : VProg P β) : Prog P (𝟙_ KlPMF) (of β) :=
  OracleComp.construct (C := fun _ => Prog P (𝟙_ KlPMF) (of β))
    (fun b => .ret (det fun _ => b))
    (fun t _ r => match t, r with
      | .inl n, r => .case (Fin (n + 1)) (𝟙_ KlPMF) (𝟙_ KlPMF) (coin n)
          (fun u => (r u).precomp (λ_ _).hom)
      | .inr x, r => .call x.1 (𝟙_ KlPMF) (det fun _ => (PUnit.unit, x.2))
          (.case (P.Out x.1).carrier (𝟙_ KlPMF) (𝟙_ KlPMF) (load (P.Out x.1))
            (fun u => (r u).precomp (λ_ _).hom)))
    oa

/-- **Running a program's denotation is running the program.** -/
theorem kernel_run_denProg (R : Resource P) {β : Type} (oa : VProg P β) (s : R.State) :
    kernel (run R (denProg oa)) ((PUnit.unit, s) : (_ ⊗ _ : KlPMF)) = runV R oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => simp [denProg, PMF.pure_bind]
  | query_bind t k ih =>
    rcases t with n | x
    · erw [runV_coin]
      simp [denProg, run, coin, run_precomp, PMF.pure_bind, PMF.bind_bind, ← ih]
    · erw [runV_ask]
      simp [denProg, run, load, run_precomp, PMF.pure_bind, ← ih]

/-- **A program ending in a verdict, as a distinguisher.** -/
def denDist (D : VProg P Bool) : Distinguisher P where
  State := 𝟙_ KlPMF
  init := 𝟙 _
  answer _ := ((denProg D).precomp (λ_ _).hom).comp (.ret (ρ_ _).inv)

/-- A program's distinguisher, attached to a resource, accepts as the program does, run against it. -/
theorem obs_attach_denDist (R : Resource P) (D : VProg P Bool) :
    (attach (denDist D) R).obs = acceptR R D := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  simp only [attach, denDist, run_comp, run_precomp, run_ret, kernel_comp', kernel_whiskerLeft',
    kernel_whiskerRight']
  simp only [kernel_id, kernel_leftUnitor_inv, kernel_leftUnitor_hom, kernel_rightUnitor_hom,
    kernel_rightUnitor_inv, kernel_associator_hom, kernel_associator_inv, PMF.pure_bind, PMF.bind_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [kernel_run_denProg]
  exact congrArg _ (funext fun _ => PMF.pure_bind _ _)

/-- **Soundness**: a program's distinguisher accepts a world as the program does, run against it. -/
theorem obs_denDist (W : Converter (Interface.empty (C := KlPMF)) P) (D : VProg P Bool) :
    obs (W.comp (denDist D)) = accept W D := by
  rw [obs_comp, obs_attach_denDist, accept]

end ACClassical.VCVio
