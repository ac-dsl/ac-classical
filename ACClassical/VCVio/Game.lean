/-
# Games: resources written in VCVio, and the arguments made about them

A computational bound is proved where VCVio's theorems live: on **games**, a memory prepared by a
coin program and an answer to each query by a coin program updating it (`Game spec`), run by a
VCVio distinguisher (`Game.run`). This file is that layer, ported from AC_DSL
(`AcDsl/Classical/{System,Par,Bad}.lean`), and its link to the model:

* **A generated resource is its game** (`accept_res`): ac-lang's classical resource, run against a
  VCVio program, accepts it exactly as often as the game its handler's code describes
  (`gameOf`). So a bound proved on the game is a bound on the specification's world.
* **Identical until bad** (`adv_le_flag`, `flag_evalDist_eq`): two games over a flagged memory that
  agree until the flag goes up are told apart at most as often as it goes up. VCVio proves this
  for simulations whose answers live in the same uniform spec they answer; a game answers an
  arbitrary interface with coin programs, so the proof is ported (as AC_DSL did), step for step.
* **Simulations and resampling** (`Game.Sim.equiv`, `Game.equiv_of_resample_inv`): two games whose
  memories correspond, exactly or in distribution, are indistinguishable.
-/
import ACClassical.VCVio.Eff
import VCVio.EvalDist.TVDist
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.OracleComp.SimSemantics.QueryImpl.Constructions

open OracleSpec OracleComp CategoryTheory MonoidalCategory AC ACLang ENNReal

noncomputable section

namespace ACClassical.VCVio

set_option linter.deprecated false

variable {ι : Type} {spec : OracleSpec ι}

/-! ## Games -/

/-- A **game** with interface `spec`: a memory `σ`, prepared by `init`, and each query answered by
a coin program that may update it. -/
structure Game (spec : OracleSpec ι) where
  /-- The memory. -/
  σ : Type
  /-- Its preparation. -/
  init : ProbComp σ
  /-- The answers. -/
  impl : QueryImpl spec (StateT σ ProbComp)

/-- Forward a coin flip, leaving the memory alone. -/
def coins (σ : Type) : QueryImpl unifSpec (StateT σ ProbComp) :=
  fun t => StateT.lift (liftM (unifSpec.query t))

/-- How a game answers a distinguisher: coins forwarded, queries answered. -/
def Game.handler (R : Game spec) : QueryImpl (unifSpec + spec) (StateT R.σ ProbComp) :=
  coins R.σ + R.impl

/-- A distinguisher: a program flipping coins and asking `spec`, ending in a verdict. -/
abbrev Dist (spec : OracleSpec ι) := OracleComp (unifSpec + spec) Bool

/-- Run a program against a game: prepare the memory, then answer every query. -/
def Game.run {β : Type} (R : Game spec) (D : OracleComp (unifSpec + spec) β) : ProbComp β := do
  let s ← R.init
  (simulateQ R.handler D).run' s

/-- How well `D` tells `R` from `S`. -/
def adv (D : Dist spec) (R S : Game spec) : ℝ :=
  |(𝒟[R.run D] {true}).toReal - (𝒟[S.run D] {true}).toReal|

/-- Two games no distinguisher tells apart. -/
def Game.Equiv (R S : Game spec) : Prop := ∀ D : Dist spec, 𝒟[R.run D] = 𝒟[S.run D]

theorem adv_congr {R R' S S' : Game spec} (hR : R.Equiv R') (hS : S.Equiv S') (D : Dist spec) :
    adv D R S = adv D R' S' := by
  simp [adv, hR D, hS D]

/-! ## Two facts about distributions -/

/-- Two bit-valued computations have the same distribution when they agree on each bit. -/
theorem evalDist_ext_bool {A B : ProbComp Bool} (h : ∀ b, Pr[= b | A] = Pr[= b | B]) :
    𝒟[A] = 𝒟[B] :=
  MeasureTheory.Measure.ext_of_singleton fun b => by simp only [evalDist_apply_singleton, h]

/-- Independent draws can be reordered. -/
theorem evalDist_bind_swap_bool {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ProbComp Bool) :
    𝒟[mx >>= fun a => my >>= fun b => f a b] = 𝒟[my >>= fun b => mx >>= fun a => f a b] :=
  evalDist_ext_bool fun b => probOutput_bind_bind_swap mx my f b

/-- Bind congruence on the support, for bit-valued continuations. -/
theorem evalDist_bind_congr_support {β : Type} {mx : ProbComp β} {f g : β → ProbComp Bool}
    (h : ∀ x ∈ support mx, 𝒟[f x] = 𝒟[g x]) : 𝒟[mx >>= f] = 𝒟[mx >>= g] :=
  evalDist_ext_bool fun b => probOutput_bind_congr fun x hx => by
    rw [← evalDist_apply_singleton, ← evalDist_apply_singleton, h x hx]

/-- Two bit-valued computations with the same distribution, as `PMF`s, have the same measure. -/
theorem evalDist_eq_of_toPMF {A B : ProbComp Bool} (h : toPMF A = toPMF B) : 𝒟[A] = 𝒟[B] :=
  evalDist_ext_bool fun b => by
    rw [← evalDist_apply_singleton, ← evalDist_apply_singleton, evalDist_singleton,
      evalDist_singleton, h]

/-- VCVio's uniform sample is the uniform distribution. -/
theorem toPMF_uniformSample (X : Type) [SampleableType X] [Fintype X] [Nonempty X] :
    toPMF ($ᵗ X) = PMF.uniformOfFintype X := by
  let : MeasurableSpace X := ⊤
  ext x
  rw [← evalDist_singleton, evalDist_apply_singleton, probOutput_uniformSample,
    PMF.uniformOfFintype_apply]

/-! ## Simulations -/

/-- A **simulation** of the game `R` by `S`: a map of memories commuting with every step. -/
structure Game.Sim (R S : Game spec) where
  /-- Where each of `R`'s memories goes. -/
  proj : R.σ → S.σ
  step : ∀ q s, Prod.map _root_.id proj <$> (R.impl q).run s = (S.impl q).run (proj s)
  init : ∀ f : S.σ → ProbComp Bool, 𝒟[R.init >>= fun s => f (proj s)] = 𝒟[S.init >>= f]

/-- **A simulation is an equivalence.** -/
theorem Game.Sim.equiv {R S : Game spec} (h : R.Sim S) : R.Equiv S := by
  intro D
  have hstep : ∀ q s, Prod.map _root_.id h.proj <$> (R.handler q).run s =
      (S.handler q).run (h.proj s) := by
    rintro (q | q) s
    · simp [Game.handler, coins, StateT.run_lift]
    · exact h.step q s
  have hrun : ∀ s, (simulateQ R.handler D).run' s = (simulateQ S.handler D).run' (h.proj s) :=
    fun s => OracleComp.run'_simulateQ_eq_of_query_map_eq R.handler S.handler h.proj hstep D s
  simp only [Game.run, hrun]
  exact h.init _

/-! ## Resampling -/

/-- **Resampling, under an invariant**: a memory of the second world resolved, in distribution,
into one of the first; if every step commutes with that, no program sees a difference. -/
theorem run'_resample_inv {S₁ S₂ : Type} (H₁ : QueryImpl spec (StateT S₁ ProbComp))
    (H₂ : QueryImpl spec (StateT S₂ ProbComp)) (sample : S₂ → ProbComp S₁) (Inv : S₂ → Prop)
    (hinv : ∀ (t : spec.Domain) (s₂ : S₂), Inv s₂ → ∀ p ∈ support ((H₂ t).run s₂), Inv p.2)
    (hstep : ∀ (t : spec.Domain) (s₂ : S₂), Inv s₂ → ∀ (k : spec.Range t → S₁ → ProbComp Bool),
      𝒟[sample s₂ >>= fun s₁ => (H₁ t).run s₁ >>= fun p => k p.1 p.2] =
        𝒟[(H₂ t).run s₂ >>= fun p => sample p.2 >>= fun s₁ => k p.1 s₁])
    (D : OracleComp spec Bool) (s₂ : S₂) (hs : Inv s₂) :
    𝒟[sample s₂ >>= fun s₁ => (simulateQ H₁ D).run' s₁] = 𝒟[(simulateQ H₂ D).run' s₂] := by
  induction D using OracleComp.inductionOn generalizing s₂ with
  | pure x =>
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact evalDist_ext_bool fun b => by simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run'_eq, StateT.run_bind, map_bind]
    rw [hstep t s₂ hs fun u s₁ => Prod.fst <$> (simulateQ H₁ (k u)).run s₁]
    exact evalDist_bind_congr_support fun p hp => by
      simpa [StateT.run'_eq] using ih p.1 p.2 (hinv t s₂ hs p hp)

/-- **Resampling, for games, under an invariant.** -/
theorem Game.equiv_of_resample_inv (R₁ R₂ : Game spec) (sample : R₂.σ → ProbComp R₁.σ)
    (Inv : R₂.σ → Prop)
    (hinv : ∀ (t : spec.Domain) (s₂ : R₂.σ), Inv s₂ →
      ∀ p ∈ support ((R₂.impl t).run s₂), Inv p.2)
    (hstep : ∀ (t : spec.Domain) (s₂ : R₂.σ), Inv s₂ →
      ∀ (k : spec.Range t → R₁.σ → ProbComp Bool),
      𝒟[sample s₂ >>= fun s₁ => (R₁.impl t).run s₁ >>= fun p => k p.1 p.2] =
        𝒟[(R₂.impl t).run s₂ >>= fun p => sample p.2 >>= fun s₁ => k p.1 s₁])
    (hinit₀ : ∀ s₂ ∈ support R₂.init, Inv s₂)
    (hinit : ∀ k : R₁.σ → ProbComp Bool,
      𝒟[R₁.init >>= k] = 𝒟[R₂.init >>= fun s₂ => sample s₂ >>= k]) :
    R₁.Equiv R₂ := by
  intro D
  have hinv' : ∀ (t : (unifSpec + spec).Domain) (s₂ : R₂.σ), Inv s₂ →
      ∀ p ∈ support ((R₂.handler t).run s₂), Inv p.2 := by
    rintro (t | t) s₂ hs p hp
    · simp [Game.handler, coins, StateT.run_lift] at hp
      obtain ⟨_, rfl⟩ := hp
      exact hs
    · exact hinv t s₂ hs p hp
  have hstep' : ∀ (t : (unifSpec + spec).Domain) (s₂ : R₂.σ), Inv s₂ →
      ∀ (k : (unifSpec + spec).Range t → R₁.σ → ProbComp Bool),
      𝒟[sample s₂ >>= fun s₁ => (R₁.handler t).run s₁ >>= fun p => k p.1 p.2] =
        𝒟[(R₂.handler t).run s₂ >>= fun p => sample p.2 >>= fun s₁ => k p.1 s₁] := by
    rintro (t | t) s₂ hs k
    · simp only [Game.handler, QueryImpl.add_apply_inl, coins, StateT.run_lift, bind_assoc,
        pure_bind]
      exact evalDist_bind_swap_bool _ _ _
    · exact hstep t s₂ hs k
  unfold Game.run
  rw [hinit]
  exact evalDist_bind_congr_support fun s₂ hs =>
    run'_resample_inv R₁.handler R₂.handler sample Inv hinv' hstep' D s₂ (hinit₀ s₂ hs)

/-! ## Identical until bad -/

variable {σ α : Type}

open scoped _root_.Classical in
private lemma probOutput_run_eq_zero_of_flag
    (impl : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_mono : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl t).run p), z.2.2 = true)
    (oa : OracleComp spec α) (s₀ : σ) (x : α) (s : σ) :
    Pr[= (x, (s, false)) | (simulateQ impl oa).run (s₀, true)] = 0 := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, probOutput_eq_zero_iff, support_bind, Set.mem_iUnion, exists_prop,
      Prod.exists, not_exists, not_and]
    intro u s' b h_mem
    have hb : b = true := h_mono t (s₀, true) rfl (u, (s', b)) h_mem
    subst hb
    exact (probOutput_eq_zero_iff _ _).1 (ih u s')

open scoped _root_.Classical in
private lemma probOutput_run_eq_of_not_flag
    (impl₁ impl₂ : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_agree_good : ∀ (t : spec.Domain) (s : σ) (u : spec.Range t) (s' : σ),
      Pr[= (u, (s', false)) | (impl₁ t).run (s, false)] =
        Pr[= (u, (s', false)) | (impl₂ t).run (s, false)])
    (h_mono₁ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true)
    (h_mono₂ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₂ t).run p), z.2.2 = true)
    (oa : OracleComp spec α) (s₀ : σ) (x : α) (s : σ) :
    Pr[= (x, (s, false)) | (simulateQ impl₁ oa).run (s₀, false)] =
      Pr[= (x, (s, false)) | (simulateQ impl₂ oa).run (s₀, false)] := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a => rfl
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
    refine tsum_congr ?_
    rintro ⟨u, ⟨s', b⟩⟩
    cases b with
    | true =>
      simp [probOutput_run_eq_zero_of_flag impl₁ h_mono₁,
        probOutput_run_eq_zero_of_flag impl₂ h_mono₂]
    | false => rw [h_agree_good t s₀ u s', ih u s']

private lemma handler_agree (impl₁ impl₂ : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_agree_good : ∀ (t : spec.Domain) (s : σ) (u : spec.Range t) (s' : σ),
      Pr[= (u, (s', false)) | (impl₁ t).run (s, false)] =
        Pr[= (u, (s', false)) | (impl₂ t).run (s, false)])
    (t : (unifSpec + spec).Domain) (s : σ) (u : (unifSpec + spec).Range t) (s' : σ) :
    Pr[= (u, (s', false)) | ((coins (σ × Bool) + impl₁) t).run (s, false)] =
      Pr[= (u, (s', false)) | ((coins (σ × Bool) + impl₂) t).run (s, false)] := by
  rcases t with t | t
  · rfl
  · exact h_agree_good t s u s'

private lemma handler_mono (impl : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_mono : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl t).run p), z.2.2 = true)
    (t : (unifSpec + spec).Domain) (p : σ × Bool) (hp : p.2 = true) :
    ∀ z ∈ support (((coins (σ × Bool) + impl) t).run p), z.2.2 = true := by
  rcases t with t | t
  · intro z hz
    simp [coins, StateT.run_lift] at hz
    obtain ⟨_, rfl⟩ := hz
    exact hp
  · exact h_mono t p hp

open scoped _root_.Classical in
private lemma sim_eq_off_flag (init : ProbComp σ)
    (impl₁ impl₂ : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_agree_good : ∀ (t : spec.Domain) (s : σ) (u : spec.Range t) (s' : σ),
      Pr[= (u, (s', false)) | (impl₁ t).run (s, false)] =
        Pr[= (u, (s', false)) | (impl₂ t).run (s, false)])
    (h_mono₁ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true)
    (h_mono₂ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₂ t).run p), z.2.2 = true)
    (D : OracleComp (unifSpec + spec) α) :
    ∀ z : α × σ × Bool, ¬z.2.2 = true →
      Pr[= z | init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run (s, false)] =
        Pr[= z | init >>= fun s => (simulateQ (coins (σ × Bool) + impl₂) D).run (s, false)] := by
  rintro ⟨x, s, b⟩ hb
  have hb' : b = false := Bool.eq_false_of_not_eq_true hb
  subst hb'
  simp only [probOutput_bind_eq_tsum]
  exact tsum_congr fun s₀ => by
    rw [probOutput_run_eq_of_not_flag _ _ (handler_agree impl₁ impl₂ h_agree_good)
      (handler_mono impl₁ h_mono₁) (handler_mono impl₂ h_mono₂) D s₀ x s]

open scoped _root_.Classical in
private lemma sim_flag_eq (init : ProbComp σ)
    (impl₁ impl₂ : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_agree_good : ∀ (t : spec.Domain) (s : σ) (u : spec.Range t) (s' : σ),
      Pr[= (u, (s', false)) | (impl₁ t).run (s, false)] =
        Pr[= (u, (s', false)) | (impl₂ t).run (s, false)])
    (h_mono₁ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true)
    (h_mono₂ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₂ t).run p), z.2.2 = true)
    (D : OracleComp (unifSpec + spec) α) :
    Pr[fun z : α × σ × Bool => z.2.2 = true |
        init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run (s, false)] =
      Pr[fun z : α × σ × Bool => z.2.2 = true |
        init >>= fun s => (simulateQ (coins (σ × Bool) + impl₂) D).run (s, false)] := by
  have h_eq := sim_eq_off_flag init impl₁ impl₂ h_agree_good h_mono₁ h_mono₂ D
  set sim₁ := init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run (s, false)
  set sim₂ := init >>= fun s => (simulateQ (coins (σ × Bool) + impl₂) D).run (s, false)
  have h₁ := probEvent_compl sim₁ (fun z : α × σ × Bool => z.2.2 = true)
  have h₂ := probEvent_compl sim₂ (fun z : α × σ × Bool => z.2.2 = true)
  simp only [NeverFail.probFailure_eq_zero, tsub_zero] at h₁ h₂
  have h_not : Pr[fun z : α × σ × Bool => ¬z.2.2 = true | sim₁] =
      Pr[fun z : α × σ × Bool => ¬z.2.2 = true | sim₂] := by
    rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
    refine tsum_congr fun z => ?_
    by_cases hz : z.2.2 = true
    · simp [hz]
    · simp [hz, h_eq z hz]
  have hne : Pr[fun z : α × σ × Bool => ¬z.2.2 = true | sim₁] ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top probEvent_le_one
  calc Pr[fun z : α × σ × Bool => z.2.2 = true | sim₁]
      = 1 - Pr[fun z : α × σ × Bool => ¬z.2.2 = true | sim₁] := by
        rw [← h₁]; exact (ENNReal.add_sub_cancel_right hne).symm
    _ = 1 - Pr[fun z : α × σ × Bool => ¬z.2.2 = true | sim₂] := by rw [h_not]
    _ = Pr[fun z : α × σ × Bool => z.2.2 = true | sim₂] := by
        rw [← h₂]; exact ENNReal.add_sub_cancel_right
          (ne_top_of_le_ne_top one_ne_top probEvent_le_one)

/-- **Identical until bad.** Two games over the same flagged memory, prepared unflagged from the
same distribution, that agree on every step which starts and ends unflagged and never lower the
flag, are told apart by `D` at most as often as the flag goes up when `D` runs against the
first. -/
theorem adv_le_flag (init : ProbComp σ) (impl₁ impl₂ : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_agree_good : ∀ (t : spec.Domain) (s : σ) (u : spec.Range t) (s' : σ),
      Pr[= (u, (s', false)) | (impl₁ t).run (s, false)] =
        Pr[= (u, (s', false)) | (impl₂ t).run (s, false)])
    (h_mono₁ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true)
    (h_mono₂ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₂ t).run p), z.2.2 = true)
    (D : Dist spec) :
    adv D ⟨σ × Bool, (·, false) <$> init, impl₁⟩ ⟨σ × Bool, (·, false) <$> init, impl₂⟩ ≤
      (𝒟[(fun z : Bool × σ × Bool => z.2.2) <$>
        (init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run (s, false))] {true}).toReal := by
  set sim₁ := init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run (s, false)
  set sim₂ := init >>= fun s => (simulateQ (coins (σ × Bool) + impl₂) D).run (s, false)
  have hrun₁ : Game.run ⟨σ × Bool, (·, false) <$> init, impl₁⟩ D = Prod.fst <$> sim₁ := by
    simp [Game.run, Game.handler, sim₁, StateT.run'_eq, map_bind]
  have hrun₂ : Game.run ⟨σ × Bool, (·, false) <$> init, impl₂⟩ D = Prod.fst <$> sim₂ := by
    simp [Game.run, Game.handler, sim₂, StateT.run'_eq, map_bind]
  calc adv D ⟨σ × Bool, (·, false) <$> init, impl₁⟩ ⟨σ × Bool, (·, false) <$> init, impl₂⟩
      = |Pr[= true | Prod.fst <$> sim₁].toReal - Pr[= true | Prod.fst <$> sim₂].toReal| := by
        simp only [adv, hrun₁, hrun₂, evalDist_apply_singleton]
    _ ≤ tvDist (Prod.fst <$> sim₁) (Prod.fst <$> sim₂) := abs_probOutput_toReal_sub_le_tvDist _ _
    _ ≤ tvDist sim₁ sim₂ := tvDist_map_le _ _ _
    _ ≤ Pr[fun z : Bool × σ × Bool => z.2.2 = true | sim₁].toReal :=
        tvDist_le_probEvent_of_probOutput_eq_of_not _
          (sim_eq_off_flag init impl₁ impl₂ h_agree_good h_mono₁ h_mono₂ D)
          (sim_flag_eq init impl₁ impl₂ h_agree_good h_mono₁ h_mono₂ D)
    _ = _ := by rw [evalDist_apply_singleton, ← probEvent_eq_eq_probOutput, probEvent_map]; rfl

/-- **Identical until bad, for the flag itself**: two worlds that agree until the flag goes up
raise it equally often, whatever each does afterwards. -/
theorem flag_evalDist_eq (init : ProbComp σ)
    (impl₁ impl₂ : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (h_agree_good : ∀ (t : spec.Domain) (s : σ) (u : spec.Range t) (s' : σ),
      Pr[= (u, (s', false)) | (impl₁ t).run (s, false)] =
        Pr[= (u, (s', false)) | (impl₂ t).run (s, false)])
    (h_mono₁ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true)
    (h_mono₂ : ∀ (t : spec.Domain) (p : σ × Bool), p.2 = true →
      ∀ z ∈ support ((impl₂ t).run p), z.2.2 = true)
    (D : OracleComp (unifSpec + spec) α) :
    𝒟[(fun z : α × σ × Bool => z.2.2) <$>
        (init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run (s, false))] =
      𝒟[(fun z : α × σ × Bool => z.2.2) <$>
        (init >>= fun s => (simulateQ (coins (σ × Bool) + impl₂) D).run (s, false))] := by
  classical
  have hflag := sim_flag_eq init impl₁ impl₂ h_agree_good h_mono₁ h_mono₂ D
  refine evalDist_ext_bool fun b => ?_
  rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map]
  cases b
  · have h₁ := probEvent_compl (init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run
      (s, false)) (fun z : α × σ × Bool => z.2.2 = true)
    have h₂ := probEvent_compl (init >>= fun s => (simulateQ (coins (σ × Bool) + impl₂) D).run
      (s, false)) (fun z : α × σ × Bool => z.2.2 = true)
    simp only [NeverFail.probFailure_eq_zero, tsub_zero] at h₁ h₂
    have e : ∀ z : α × σ × Bool, (z.2.2 = false) ↔ ¬z.2.2 = true := by simp
    simp only [Function.comp_def, e]
    rw [← hflag] at h₂
    have hne : Pr[fun z : α × σ × Bool => z.2.2 = true |
        init >>= fun s => (simulateQ (coins (σ × Bool) + impl₁) D).run (s, false)] ≠ ⊤ :=
      ne_top_of_le_ne_top one_ne_top probEvent_le_one
    exact (ENNReal.add_right_inj hne).1 (h₁.trans h₂.symm)
  · simpa [Function.comp_def] using hflag

/-! ## A generated resource is its game -/

section res

variable {I J : CIface KlPMF} {Ts : List (RegTy KlPMF)}

open KlPMF

/-- **The game a generated resource's handler describes**: its registers' values as memory,
prepared by its initial code; each question answered by its handler's code. -/
@[reducible] def gameOf (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty (I.sum J) Ts) : Game (qspec (I.iface ⊕ᵢ J.iface)) where
  σ := Vals Ts
  init := Eff.toP init
  impl
    | ⟨.inl i, q⟩ => StateT.mk fun v => Eff.toP (h (.inl i) q v)
    | ⟨.inr j, q⟩ => StateT.mk fun v => Eff.toP (h (.inr j) q v)

theorem runV_res (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty (I.sum J) Ts) {β : Type} (D : VProg (I.iface ⊕ᵢ J.iface) β)
    (v : Vals Ts) :
    runV (CIface.unsum (CIface.Handler.res init h)) D (ev Ts v) =
      (toPMF ((simulateQ (gameOf init h).handler D).run v)).map fun p => (p.1, ev Ts p.2) := by
  induction D using OracleComp.inductionOn generalizing v with
  | pure b => simp [StateT.run_pure, PMF.pure_map]
  | query_bind x k ih =>
    rcases x with n | ⟨i | j, q⟩
    · erw [runV_coin]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, Game.handler, QueryImpl.add_apply_inl, coins, StateT.run_lift,
        bind_assoc, pure_bind]
      erw [toPMF_query_bind]
      simp only [PMF.map_bind, ih]
      rfl
    · erw [runV_ask]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, toPMF_bind]
      erw [kernel_res_step init h (.inl i) q v]
      simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
      simp only [Game.handler, QueryImpl.add_apply_inr, gameOf, StateT.run_mk, toPMF_toP]
      exact congrArg _ (funext fun (p : _ × Vals Ts) => ih p.1 p.2)
    · erw [runV_ask]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, toPMF_bind]
      erw [kernel_res_step init h (.inr j) q v]
      simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
      simp only [Game.handler, QueryImpl.add_apply_inr, gameOf, StateT.run_mk, toPMF_toP]
      exact congrArg _ (funext fun (p : _ × Vals Ts) => ih p.1 p.2)

/-- **A generated resource accepts a program as its game does.** -/
theorem accept_res (init : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty (I.sum J) Ts) (D : VProg (I.iface ⊕ᵢ J.iface) Bool) :
    accept (CIface.unsum (CIface.Handler.res init h)).toConv D =
      (𝒟[(gameOf init h).run D] {true}).toReal := by
  rw [evalDist_singleton]
  unfold accept acceptR
  congr 2
  erw [kernel_res_init init h]
  simp only [PMF.bind_map, Function.comp_def, Game.run, StateT.run'_eq, toPMF_bind, toPMF_map,
    toPMF_toP]
  refine congrArg _ (funext fun v => ?_)
  erw [runV_res init h D v]
  simp [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]

end res

end ACClassical.VCVio
