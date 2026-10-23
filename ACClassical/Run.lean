/-
# Classical code, run against a resource

A generated world is made of classical converters stacked on resources. In the classical model a
converter's answer, run against a resource `R`, is its code run against `R`: a draw is the uniform
distribution, a question is `R`'s step (`kernel_run_answer`, by induction on the code, as
`kernel_res_step` is for a resource alone). With the morphism-level forms (`run_answer`,
`res_step`, `close_answer`, …), a proof about a generated world computes its steps as kernels of
Lean functions, never unfolding generated morphisms.
-/
import ACClassical.Eff

open CategoryTheory MonoidalCategory AC ACLang

noncomputable section

namespace ACClassical.KlPMF

variable {I : CIface KlPMF} (R : Resource I.iface)

/-- Classical code asking `I`, run against `R`: a draw is uniform, a question is `R`'s step. -/
def runE {α : Type} : Eff I α → R.State → PMF (α × R.State)
  | .pure a, s => PMF.pure (a, s)
  | @Eff.draw _ _ _ _ _ _ _ _ X _ _ _ k, s =>
      (PMF.uniformOfFintype X).bind fun x => runE (k x) s
  | .ask i q k, s =>
      (kernel (R.step i) ((q, s) : (_ ⊗ _ : KlPMF))).bind fun p => runE (k p.1) p.2

@[simp] theorem runE_pure {α : Type} (a : α) (s : R.State) :
    runE R (pure a : Eff I α) s = PMF.pure (a, s) := rfl

/-- A question, asked: `R`'s step, then the rest. Stated with the result type free, so that it
matches code whose answer type is written out (`show Eff _ G from …`), as generated code's is. -/
theorem runE_ask {α : Type} (i : I.Port) (q : I.Q i) (k : I.A i → Eff I α) (s : R.State) :
    runE R (Eff.ask i q k) s =
      (kernel (R.step i) ((q, s) : (_ ⊗ _ : KlPMF))).bind fun p => runE R (k p.1) p.2 := rfl

/-- Code that is done, as the constructor. -/
@[simp] theorem runE_pure_ctor {α : Type} (a : α) (s : R.State) :
    runE R (Eff.pure a : Eff I α) s = PMF.pure (a, s) := rfl

@[simp] theorem runE_bind {α β : Type} (c : Eff I α) (f : α → Eff I β) (s : R.State) :
    runE R (c >>= f) s = (runE R c s).bind fun p => runE R (f p.1) p.2 := by
  induction c generalizing s with
  | pure a => simp [runE, PMF.pure_bind]
  | draw X k ih => simp only [Eff.draw_bind, runE, ih, PMF.bind_bind]
  | ask i q k ih => simp only [Eff.ask_bind, runE, ih, PMF.bind_bind]

@[simp] theorem runE_map {α β : Type} (f : α → β) (c : Eff I α) (s : R.State) :
    runE R (f <$> c) s = (runE R c s).map fun p => (f p.1, p.2) := by
  rw [← bind_pure_comp, runE_bind]
  simp [PMF.map, Function.comp_def]

@[simp] theorem runE_query (i : I.Port) (q : I.Q i) (s : R.State) :
    runE R (Eff.query i q) s = kernel (R.step i) ((q, s) : (_ ⊗ _ : KlPMF)) := by
  simp [Eff.query, runE, PMF.bind_pure]

@[simp] theorem runE_uniform (X : Type) [Fintype X] [Nonempty X] [CanHold KlPMF X] (s : R.State) :
    runE R (Eff.uniform (I := I) X) s = (PMF.uniformOfFintype X).map fun x => (x, s) := by
  simp [Eff.uniform, runE, PMF.map]
  rfl

/-- **Compiled code, run against a resource, is the code run against it.** -/
theorem kernel_run_toProg {α : Type} {B : KlPMF} (c : Eff I α)
    (k : α → Prog I.iface (𝟙_ KlPMF) B) (s : R.State) :
    kernel (run R (c.toProg (Γ := []) k)) ((PUnit.unit, s) : (_ ⊗ _ : KlPMF)) =
      (runE R c s).bind fun p => kernel (run R (k p.1)) ((PUnit.unit, p.2) : (_ ⊗ _ : KlPMF)) := by
  induction c generalizing s with
  | pure a =>
    show kernel (run R (k a)) _ = (PMF.pure (a, s)).bind _
    rw [PMF.pure_bind]
  | draw X c ih =>
    simp only [Eff.toProg, sampleAt, runE]
    simp [run_precomp, intro, split, join, appendIso, PMF.bind_bind, PMF.pure_bind, ih]
    rfl
  | ask i q c ih =>
    simp only [Eff.toProg, runE]
    simp [run_precomp, intro, split, join, appendIso, PMF.bind_bind, PMF.pure_bind, ih]

/-- Reading the registers of the state, run against a resource: the branch for the values held. -/
theorem kernel_run_readVals {B : KlPMF} :
    (Ts : List (RegTy KlPMF)) → (k : Vals Ts → Prog I.iface (𝟙_ KlPMF) B) → (v : Vals Ts) →
    (s : R.State) →
      kernel (run R (readVals Ts k)) ((ev Ts v, s) : (_ ⊗ _ : KlPMF)) =
        kernel (run R (k v)) ((PUnit.unit, s) : (_ ⊗ _ : KlPMF))
  | [], k, ⟨⟩, s => rfl
  | T :: Ts, k, (x, vs), s => by
    simp only [readVals, run, run_precomp, register_case, kernel_caseK, ev_cons]
    simp [PMF.pure_bind, kernel_run_readVals Ts]

/-- **A classical converter's answer, run against a resource**: its code, run against it, on the
question and the state's values. -/
theorem kernel_run_answer {O : CIface KlPMF} {Ts : List (RegTy KlPMF)} (h : CIface.Handler I O Ts)
    (j : O.Port) (q : O.Q j) (v : Vals Ts) (s : R.State) :
    kernel (run R (h.answer j)) ((((q, ev Ts v) : (_ ⊗ _ : KlPMF)), s) : (_ ⊗ _ : KlPMF)) =
      (runE R (h j q v) s).bind fun p =>
        PMF.pure ((((p.1.1, ev Ts p.1.2) : (_ ⊗ _ : KlPMF)), p.2) : (_ ⊗ _ : KlPMF)) := by
  have := kernel_run_readVals R (RegTy.of (O.Q j) :: Ts)
    (fun qv => (h j qv.1 qv.2).toProg (Γ := []) fun av =>
      .ret (writeVals (RegTy.of (O.A j) :: Ts) av)) (q, v) s
  simp only [CIface.Handler.answer] at this ⊢
  rw [ev_cons] at this
  rw [this, kernel_run_toProg]
  simp

/-- A state of registers, as the values it holds (`ev`'s inverse). -/
def unev : (Ts : List (RegTy KlPMF)) → (ctx (regs Ts) : KlPMF) → Vals Ts
  | [], _ => PUnit.unit
  | _ :: Ts, p => (p.1, unev Ts p.2)

theorem ev_unev : (Ts : List (RegTy KlPMF)) → (w : (ctx (regs Ts) : KlPMF)) → ev Ts (unev Ts w) = w
  | [], ⟨⟩ => rfl
  | _ :: Ts, (x, w) => by simp [unev, ev_unev Ts w]

/-- **A classical converter's answer, run against a resource**, as a kernel. -/
theorem run_answer {O : CIface KlPMF} {Ts : List (RegTy KlPMF)} (h : CIface.Handler I O Ts)
    (j : O.Port) : run R (h.answer j) = ofKernel fun (x : ((O.iface.In j ⊗ ctx (regs Ts)) ⊗ R.State : KlPMF)) =>
      (runE R (h j x.1.1 (unev Ts x.1.2)) x.2).bind fun p =>
        PMF.pure ((((p.1.1, ev Ts p.1.2) : (_ ⊗ _ : KlPMF)), p.2) : (_ ⊗ _ : KlPMF)) := by
  refine hom_ext fun ⟨⟨q, w⟩, s⟩ => ?_
  conv_lhs => rw [← ev_unev Ts w]
  exact kernel_run_answer R h j q (unev Ts w) s

/-- **A classical resource's step**, as a kernel. -/
theorem res_step {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts)
    (j : O.Port) : (CIface.Handler.res init h).step j =
      ofKernel fun (x : (O.iface.In j ⊗ ctx (regs Ts) : KlPMF)) =>
        (toPMF (h j x.1 (unev Ts x.2))).bind fun p => PMF.pure ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := by
  refine hom_ext fun ⟨q, w⟩ => ?_
  conv_lhs => rw [← ev_unev Ts w]
  exact kernel_res_step init h j q (unev Ts w)

/-- **A classical resource's preparation**, as a kernel. -/
theorem res_init {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    (CIface.Handler.res init h).init = ofKernel fun _ => (toPMF init).map (ev Ts) :=
  hom_ext fun _ => kernel_res_init init h

/-- **A classical converter's preparation**, as a kernel. -/
theorem close_init {Ts : List (RegTy KlPMF)} (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) :
    (init.toProg (Γ := []) fun v => Prog.ret (writeVals Ts v)).close =
      ofKernel fun _ => (toPMF init).map (ev Ts) :=
  hom_ext fun u => by cases u; rw [kernel_toProg]; simp [PMF.map, Function.comp_def]

/-- **A classical resource's answer**, as a kernel. -/
theorem close_answer {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (h : CIface.Handler CIface.empty O Ts) (j : O.Port) : (h.answer j).close =
      ofKernel fun (x : (O.iface.In j ⊗ ctx (regs Ts) : KlPMF)) =>
        (toPMF (h j x.1 (unev Ts x.2))).bind fun p => PMF.pure ((p.1, ev Ts p.2) : (_ ⊗ _ : KlPMF)) := by
  refine hom_ext fun ⟨q, w⟩ => ?_
  conv_lhs => rw [← ev_unev Ts w]
  have := kernel_readVals (RegTy.of (O.Q j) :: Ts)
    (fun qv => (h j qv.1 qv.2).toProg (Γ := []) fun av =>
      .ret (writeVals (RegTy.of (O.A j) :: Ts) av)) (q, unev Ts w)
  simp only [CIface.Handler.answer] at this ⊢
  rw [ev_cons] at this
  rw [this, kernel_toProg]
  simp

end ACClassical.KlPMF
