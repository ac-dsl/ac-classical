/-
# The classical cost model: distinguishers written in VCVio, counted in queries

**`vcvQueries`**: a distinguisher is within `q` when it accepts every world exactly as some VCVio
program asking at most `q` questions does (`Within`). Coins are free; so is any computation in
Lean, which no cost model can charge for. So the classes contain exactly the distinguishers that
*are* bounded VCVio programs, up to what can be observed of them, and every such program's
denotation is one (`denDist_mem`): the classes are not empty. Distinguishers not written in VCVio
are in no class (AC_DSL's choice, confirmed by the user on 2026-10-23).

**What this model cannot say.** Time is not measured: a distinguisher may brute-force a discrete
logarithm in Lean at no cost. So a computational assumption (DLog, a PRG, …) has **no** true bound
`< 1` here, and must never be discharged or assumed with one. What is true is a reduction's bound:
the advantage of an explicit distinguisher built from the given one. Bounds that hold against
query-bounded programs, such as a random oracle's, are true and provable here
(`ACClassicalTest.VCVio.Oracle`).

**Overheads.** A converter presented by code asking at most `k` questions per question it answers
turns a program within `q` into one within `k * q` (`overhead_vcv`): absorbing commutes with writing
in VCVio (`accept_glue`). Generated converters and resources, relays, and the core's stacks and
halves of presented converters are presented (`presWithin_*`, `resPres_res`), all tagged
`@[overhead]` for `#strength`.
-/
import ACClassical.VCVio.Eff
import ACClassical.VCVio.Pres
import ACLang.Editor.Strength

open OracleSpec OracleComp CategoryTheory MonoidalCategory AC ACLang

noncomputable section

namespace ACClassical.VCVio

open KlPMF

/-- **The VCVio queries cost model**: a distinguisher within `q` accepts every world as a VCVio
program asking at most `q` questions does. -/
abbrev vcvQueries : CostModel KlPMF where
  Budget := ℕ
  Within D q := ∃ D' : VProg _ Bool, D'.IsQueryBoundP isAsk q ∧
    ∀ W : Converter (Interface.empty (C := KlPMF)) _, obs (W.comp D) = accept W D'
  mono h hD := let ⟨D', hb, he⟩ := hD; ⟨D', hb.mono h, he⟩

variable {P Q S X : Interface KlPMF}

/-- **Every bounded program's distinguisher is within its bound**: the classes are not empty. -/
theorem denDist_mem (D : VProg P Bool) {q : ℕ} (h : D.IsQueryBoundP isAsk q) :
    denDist D ∈ vcvQueries.cls q :=
  ⟨D, h, fun W => obs_denDist W D⟩

/-- **Absorbing a presented converter multiplies the questions.** -/
@[overhead] theorem overhead_vcv {α : Converter P Q} {k : ℕ} (h : PresWithin α k) :
    Overhead vcvQueries α fun q => k * q := by
  obtain ⟨p, hk⟩ := h
  rintro D q ⟨D', hb, he⟩
  refine ⟨glue p D', glue_isQueryBoundP p hk D' hb, fun W => ?_⟩
  rw [← obs_congr (Converter.assocHom W α D).equiv, he, accept_glue]

/-! ## What is presented -/

/-- `R`, as a world, is presented by code asking at most `k` questions. (A predicate on the
resource, so that `#strength` reads a sealed resource through its definition; a structure, so that
no fact about `PresWithin` unifies with it by unfolding.) -/
structure ResPres (R : Resource P) (k : ℕ) : Prop where
  pres : PresWithin R.toConv k

@[overhead] theorem presWithin_toConv {R : Resource P} {k : ℕ} (h : ResPres R k) :
    PresWithin R.toConv k := h.pres

/-- A generated resource asks nothing. -/
@[overhead] theorem resPres_res {O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler CIface.empty O Ts) :
    ResPres (CIface.Handler.res init h) 0 := by
  refine ⟨⟨presRes init h, fun j q v => ?_⟩⟩
  exact isQueryBoundP_liftComp _ 0

/-- A resource on the classical sum of faces, read on the core's sum (`CIface.unsum`: a generated
resource), asks what it asks. -/
@[overhead] theorem resPres_unsum {I J : CIface KlPMF} {R : Resource (I.sum J).iface} {k : ℕ}
    (h : ResPres R k) : ResPres (CIface.unsum R) k := by
  constructor
  obtain ⟨p, hk⟩ := h.pres
  let p' : Pres (CIface.unsum R).toConv :=
    { τ := p.τ, enc := p.enc, init := p.init
      impl := fun | .inl i, q, t => p.impl (.inl i) q t | .inr j, q, t => p.impl (.inr j) q t
      init_eq := p.init_eq
      run_eq := fun R' j q t s => by
        rcases j with i | j
        exacts [p.run_eq R' (.inl i) q t s, p.run_eq R' (.inr j) q t s] }
  refine ⟨p', fun j q t => ?_⟩
  rcases j with i | j
  exacts [hk (.inl i) q t, hk (.inr j) q t]

/-- A generated converter asks what its code asks. -/
@[overhead] theorem presWithin_conv {I O : CIface KlPMF} {Ts : List (RegTy KlPMF)}
    (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts)) (h : CIface.Handler I O Ts) {k : ℕ}
    (hh : h.AsksPer k) : PresWithin (h.conv init) k :=
  ⟨presConv init h, fun j q v => isQueryBoundP_toV _ (hh j q v)⟩

@[overhead] theorem presWithin_id (P : Interface KlPMF) : PresWithin (Converter.id P) 1 :=
  ⟨presId P, fun i q _ => by simp [presId]⟩

@[overhead] theorem presWithin_relay (m : Relabel P Q) : PresWithin (Converter.relay m) 1 :=
  ⟨presRelay m, fun j q _ => by simp [presRelay]⟩

@[overhead] theorem presWithin_parL {α : Converter P Q} {k : ℕ} (h : PresWithin α k)
    (X : Interface KlPMF) : PresWithin (α.parL X) (max k 1) := by
  obtain ⟨p, hk⟩ := h
  refine ⟨presParL p X, fun j q t => ?_⟩
  rcases j with j | i
  · exact (isQueryBoundP_embedLV _ (hk j q t)).mono (le_max_left _ _)
  · simp [presParL]

@[overhead] theorem presWithin_parR (Q : Interface KlPMF) {β : Converter X S} {k : ℕ}
    (h : PresWithin β k) : PresWithin (Converter.parR Q β) (max k 1) := by
  obtain ⟨p, hk⟩ := h
  refine ⟨presParR Q p, fun j q t => ?_⟩
  rcases j with j | i
  · simp [presParR]
  · exact (isQueryBoundP_embedRV _ (hk i q t)).mono (le_max_left _ _)

/-- **Side by side asks the larger**: a question on one half is answered by that half's code alone, the
other half only passes it on. (`par` is `parL` then `parR`; their product would charge `max k 1 * max l 1`.) -/
@[overhead] theorem presWithin_par {α : Converter P Q} {β : Converter X S} {k l : ℕ}
    (hα : PresWithin α k) (hβ : PresWithin β l) : PresWithin (α.par β) (max k l) := by
  obtain ⟨pα, ha⟩ := hα
  obtain ⟨pβ, hb⟩ := hβ
  refine ⟨presComp (presParL pα X) (presParR Q pβ), fun j q t => ?_⟩
  simp only [presComp, isQueryBoundP_map_iff]
  rcases j with j | i
  · -- a question on the left: `α`'s code answers it, after one question to the pass-through
    show IsQueryBoundP (glueRun (presParL pα X) ((fun a => (a, t.1)) <$> askQ (P := Q ⊕ᵢ X) (Sum.inl j) q) t.2) isAsk _
    rw [map_eq_bind_pure_comp]
    erw [glueRun_ask]
    exact (isQueryBoundP_bind (isQueryBoundP_embedLV _ (ha j q t.2)) (m := 0)
      fun a _ => by simp).mono (by simp)
  · -- a question on the right: `β`'s code answers it; each of its questions only passes
    refine (glueRun_isQueryBoundP_on (presParL pα X) (S := fun j' => ∃ i', j' = Sum.inr i') (k := 1)
      (fun j' q' t' ⟨i', hi⟩ => by subst hi; simp [presParL]) _ (allQueriesSatisfy_embedRV _) (n := l)
      (isQueryBoundP_embedRV _ (hb i q t.1)) t.2).mono ?_
    simp

@[overhead] theorem presWithin_comp {α : Converter P Q} {β : Converter Q S} {a b : ℕ}
    (hα : PresWithin α a) (hβ : PresWithin β b) : PresWithin (α.comp β) (a * b) := by
  obtain ⟨pα, ha⟩ := hα
  obtain ⟨pβ, hb⟩ := hβ
  refine ⟨presComp pα pβ, fun k q t => ?_⟩
  simp only [presComp, isQueryBoundP_map_iff]
  exact glueRun_isQueryBoundP pα ha _ (hb k q t.1) t.2

end ACClassical.VCVio
