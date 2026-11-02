/-
# The core's combinators are presented by VCVio code

The identity and every relay ask the question they are asked; `α ‖ id` and `id ‖ β` run the
presented converter's code on one half and pass the other half through; a stack runs the upper
code with the lower code substituted for its questions (`glueRun`). So every converter the core
builds from presented ones is presented, with a bound on its questions: one per question for
relays, `max k 1` beside a pass-through, `a * b` for a stack (`ACClassical.VCVio.Cost`).
-/
import ACClassical.VCVio.Absorb

open OracleSpec OracleComp CategoryTheory MonoidalCategory AC

noncomputable section

namespace ACClassical.VCVio

open KlPMF

variable {P Q S X : Interface KlPMF}

/-- An identity of objects, as a kernel: the cast. -/
@[simp] theorem kernel_eqToHom {A B : KlPMF} (h : A = B) (a : A) :
    kernel (eqToHom h) a = PMF.pure (cast (congrArg KlPMF.carrier h) a) := by
  subst h; rfl

/-- Casting a pair along an identity of its left objects casts the left component. -/
theorem cast_tensor {A B C : KlPMF} (h : A = B) (h' : (A ⊗ C : KlPMF).carrier = (B ⊗ C : KlPMF).carrier)
    (x : (A ⊗ C : KlPMF)) : cast h' x = ((cast (congrArg KlPMF.carrier h) x.1, x.2) : (B ⊗ C : KlPMF)) := by
  subst h; rfl

/-! ## Relays -/

/-- **The identity, presented**: ask the question asked. -/
noncomputable def presId (P : Interface KlPMF) : Pres (Converter.id P) where
  τ := PUnit
  enc _ := PUnit.unit
  init := pure PUnit.unit
  impl i q _ := (fun a => (a, PUnit.unit)) <$> askQ i q
  init_eq := by
    show PMF.pure PUnit.unit = PMF.map (fun _ => PUnit.unit) (PMF.pure PUnit.unit)
    rw [PMF.pure_map]
  run_eq R i q _ s := by
    simp [Converter.id, run, PMF.pure_bind, PMF.map, Function.comp_def]
    rfl

/-- **A relay, presented**: ask the question at the port that realises the one asked. -/
noncomputable def presRelay (m : Relabel P Q) : Pres (Converter.relay m) where
  τ := PUnit
  enc _ := PUnit.unit
  init := pure PUnit.unit
  impl j q _ := (fun a => (cast (congrArg KlPMF.carrier (m.hOut j).symm) a, PUnit.unit)) <$>
    askQ (m.f j) (cast (congrArg KlPMF.carrier (m.hIn j)) q)
  init_eq := by
    show PMF.pure PUnit.unit = PMF.map (fun _ => PUnit.unit) (PMF.pure PUnit.unit)
    rw [PMF.pure_map]
  run_eq R j q _ s := by
    simp [Converter.relay, run, PMF.pure_bind, PMF.map, Function.comp_def]
    rw [cast_tensor (m.hIn j)]
    simp only [cast_tensor (m.hOut j).symm]
    rfl

/-! ## One half -/

/-- A program asking `P`, as one asking `P ⊕ᵢ X`: its questions go left. -/
noncomputable def embedLV {β : Type} (oa : VProg P β) : VProg (P ⊕ᵢ X) β :=
  OracleComp.construct (C := fun _ => VProg (P ⊕ᵢ X) β) pure
    (fun t _ r => match t, r with
      | .inl n, r => coinQ n >>= r
      | .inr y, r => askQ (P := P ⊕ᵢ X) (.inl y.1) y.2 >>= r)
    oa

/-- A program asking `X`, as one asking `P ⊕ᵢ X`: its questions go right. -/
noncomputable def embedRV {β : Type} (oa : VProg X β) : VProg (P ⊕ᵢ X) β :=
  OracleComp.construct (C := fun _ => VProg (P ⊕ᵢ X) β) pure
    (fun t _ r => match t, r with
      | .inl n, r => coinQ n >>= r
      | .inr y, r => askQ (P := P ⊕ᵢ X) (.inr y.1) y.2 >>= r)
    oa

@[simp] theorem embedLV_coin {β : Type} (n : ℕ) (k : Fin (n + 1) → VProg P β) :
    embedLV (X := X) (coinQ n >>= k) = coinQ n >>= fun u => embedLV (k u) := rfl

@[simp] theorem embedLV_ask {β : Type} (i : P.Port) (q : (P.In i).carrier)
    (k : (P.Out i).carrier → VProg P β) :
    embedLV (X := X) (askQ i q >>= k) = askQ (P := P ⊕ᵢ X) (.inl i) q >>= fun a => embedLV (k a) :=
  rfl

@[simp] theorem embedRV_coin {β : Type} (n : ℕ) (k : Fin (n + 1) → VProg X β) :
    embedRV (P := P) (coinQ n >>= k) = coinQ n >>= fun u => embedRV (k u) := rfl

@[simp] theorem embedRV_ask {β : Type} (i : X.Port) (q : (X.In i).carrier)
    (k : (X.Out i).carrier → VProg X β) :
    embedRV (P := P) (askQ i q >>= k) = askQ (P := P ⊕ᵢ X) (.inr i) q >>= fun a => embedRV (k a) :=
  rfl

theorem runV_embedLV (R : Resource (P ⊕ᵢ X)) {β : Type} (oa : VProg P β) (s : R.State) :
    runV R (embedLV oa) s = runV R.restrictL oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => rfl
  | query_bind t k ih =>
    rcases t with n | ⟨i, q⟩
    · erw [runV_coin, runV_coin]; exact congrArg _ (funext fun u => ih u s)
    · erw [runV_ask, runV_ask]; exact congrArg _ (funext fun p => ih p.1 p.2)

theorem runV_embedRV (R : Resource (P ⊕ᵢ X)) {β : Type} (oa : VProg X β) (s : R.State) :
    runV R (embedRV oa) s = runV R.restrictR oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure b => rfl
  | query_bind t k ih =>
    rcases t with n | ⟨i, q⟩
    · erw [runV_coin, runV_coin]; exact congrArg _ (funext fun u => ih u s)
    · erw [runV_ask, runV_ask]; exact congrArg _ (funext fun p => ih p.1 p.2)

theorem isQueryBoundP_embedLV {β : Type} (oa : VProg P β) {n : ℕ} (h : oa.IsQueryBoundP isAsk n) :
    (embedLV (X := X) oa).IsQueryBoundP isAsk n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure b => trivial
  | query_bind t k ih =>
    erw [isQueryBoundP_query_bind_iff] at h
    rcases t with m | ⟨i, q⟩
    · erw [embedLV_coin, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (isAsk_inl m), fun u => by simpa [isAsk] using ih u (by simpa [isAsk] using h.2 u)⟩
    · erw [embedLV_ask, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (h.1.resolve_left (by simp)),
        fun u => by simpa [isAsk] using ih u (by simpa [isAsk] using h.2 u)⟩

theorem isQueryBoundP_embedRV {β : Type} (oa : VProg X β) {n : ℕ} (h : oa.IsQueryBoundP isAsk n) :
    (embedRV (P := P) oa).IsQueryBoundP isAsk n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure b => trivial
  | query_bind t k ih =>
    erw [isQueryBoundP_query_bind_iff] at h
    rcases t with m | ⟨i, q⟩
    · erw [embedRV_coin, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (isAsk_inl m), fun u => by simpa [isAsk] using ih u (by simpa [isAsk] using h.2 u)⟩
    · erw [embedRV_ask, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (h.1.resolve_left (by simp)),
        fun u => by simpa [isAsk] using ih u (by simpa [isAsk] using h.2 u)⟩

theorem allQueriesSatisfy_embedRV {β : Type} (oa : VProg X β) :
    AllQueriesSatisfy (embedRV (P := P) oa) (onPorts fun j => ∃ i, j = Sum.inr i) := by
  induction oa using OracleComp.inductionOn with
  | pure b => trivial
  | query_bind t k ih =>
    rcases t with m | ⟨i, q⟩
    · erw [embedRV_coin, allQueriesSatisfy_query_bind_iff]; exact ⟨trivial, fun u => ih u⟩
    · erw [embedRV_ask, allQueriesSatisfy_query_bind_iff]; exact ⟨⟨i, rfl⟩, fun u => ih u⟩

/-- **`α ‖ id`, presented**: `α`'s code on the left, the right passed through. -/
noncomputable def presParL {α : Converter P Q} (p : Pres α) (X : Interface KlPMF) : Pres (α.parL X) where
  τ := p.τ
  enc := p.enc
  init := p.init
  impl
    | .inl j, q, t => embedLV (p.impl j q t)
    | .inr i, q, t => (fun a => (a, t)) <$> askQ (P := P ⊕ᵢ X) (.inr i) q
  init_eq := p.init_eq
  run_eq R j q t s := by
    rcases j with j | i
    · show kernel (run R (α.answer j).embedL) _ = _
      rw [run_embedL, p.run_eq, runV_embedLV]
    · show kernel (run R (Prog.pass (P := P ⊕ᵢ X) (.inr i) α.State)) _ = _
      simp [run_pass, PMF.pure_bind, PMF.map, Function.comp_def]
      rfl

/-- **`id ‖ β`, presented**: the left passed through, `β`'s code on the right. -/
noncomputable def presParR (Q : Interface KlPMF) {β : Converter X S} (p : Pres β) : Pres (Converter.parR Q β) where
  τ := p.τ
  enc := p.enc
  init := p.init
  impl
    | .inl j, q, t => (fun a => (a, t)) <$> askQ (P := Q ⊕ᵢ X) (.inl j) q
    | .inr i, q, t => embedRV (p.impl i q t)
  init_eq := p.init_eq
  run_eq R j q t s := by
    rcases j with j | i
    · show kernel (run R (Prog.pass (P := Q ⊕ᵢ X) (.inl j) β.State)) _ = _
      simp [run_pass, PMF.pure_bind, PMF.map, Function.comp_def]
      rfl
    · show kernel (run R (β.answer i).embedR) _ = _
      rw [run_embedR, p.run_eq, runV_embedRV]

/-! ## Stacks -/

/-- **A stack, presented**: the upper code, with the lower code substituted for its questions. -/
noncomputable def presComp {α : Converter P Q} {β : Converter Q S} (pα : Pres α) (pβ : Pres β) :
    Pres (α.comp β) where
  τ := pβ.τ × pα.τ
  enc t := ((pβ.enc t.1, pα.enc t.2) : (_ ⊗ _ : KlPMF))
  init := do
    let ta ← pα.init
    let tb ← pβ.init
    pure (tb, ta)
  impl k q t := (fun x => (x.1.1, (x.1.2, x.2))) <$> glueRun pα (pβ.impl k q t.1) t.2
  init_eq := by
    simp only [Converter.comp, kernel_comp', kernel_whiskerLeft', kernel_whiskerRight',
      kernel_leftUnitor_inv, PMF.pure_bind, pα.init_eq, pβ.init_eq, toPMF_bind, toPMF_pure,
      PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.pure_map]
  run_eq R k q t s := by
    rw [run_comp_answer]
    simp only [kernel_comp, kernel_whiskerRight, kernel_associator_inv, kernel_associator_hom,
      PMF.pure_bind]
    erw [pβ.run_eq (attach α R) k q t.1 (pα.enc t.2, s)]
    rw [runV_attach, runV_map]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, kernel_comp,
      kernel_whiskerRight, kernel_associator_inv, kernel_associator_hom]

end ACClassical.VCVio
