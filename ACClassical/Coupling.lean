/-
# Couplings of classical resources

Two classical resources on one face are equivalent when a kernel from one's state to the other's
commutes with their preparations and every step: an equation between the `PMF` computations their
handlers' code describes — Lean functions, stated port by port. Up to a normaliser `ν` (a kernel
that makes a state reachable, as `Resource.HomOn`), the steps need commute only from normal states.

With `fuse_q` (ac-helpers), which turns the ideal and the real world of a claim into two classical
resources on one face, this is a claim's security proof: the coupling, and its equations. The tactic
`couple κ up to ν [N, …]` does all but the coupling's own mathematics: it fuses both worlds, applies
the theorem, and computes each equation from the code (`fused_step`), port by port, splitting a state
register only where the code looks at it (`split_state`). `couple_map f [N, …]` is the same for two
classical converters and a map between their states (`conv_equiv_of_map`), as availability needs.
-/
import ACClassical.Run
import ACHelpers.Core.Unfold
import ACHelpers.Fuse.Tactic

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

/-- **A coupling**: two classical resources are equivalent when the kernel `κ` commutes with their
preparations and their steps. -/
theorem res_equiv_of_coupling' (i : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (i' : Eff (CIface.empty (C := KlPMF)) (Vals Ts'))
    (h' : CIface.Handler CIface.empty O Ts') (κ : Vals Ts → PMF (Vals Ts'))
    (init : (toPMF i).bind κ = toPMF i')
    (step : ∀ j q v, (toPMF (h j q v)).bind (fun p => (κ p.2).map (p.1, ·)) = (κ v).bind fun w => toPMF (h' j q w)) :
    (h.res i).toConv ≈ (h'.res i').toConv :=
  res_equiv_of_coupling i h i' h' PMF.pure κ (PMF.bind_pure _) (fun j q v => by simp [PMF.map, Function.comp_def])
    init fun j q v => by simpa using step j q v

/-- Binding on what `p` can give: continuations that agree there agree. -/
theorem _root_.PMF.bind_congr_support {α β : Type} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  refine PMF.ext fun b => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

open Classical in
/-- **A coupling on an invariant**: two classical resources are equivalent when the kernel `κ`
commutes with preparation and with every step taken from a state where `Inv` holds, which
preparation establishes and every step keeps. -/
theorem res_equiv_of_inv (i : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (i' : Eff (CIface.empty (C := KlPMF)) (Vals Ts'))
    (h' : CIface.Handler CIface.empty O Ts') (Inv : Vals Ts → Prop) (v₀ : Vals Ts) (hv₀ : Inv v₀)
    (κ : Vals Ts → PMF (Vals Ts'))
    (init_inv : ∀ v ∈ (toPMF i).support, Inv v)
    (step_inv : ∀ j q w, Inv w → ∀ p ∈ (toPMF (h j q w)).support, Inv p.2)
    (init : (toPMF i).bind κ = toPMF i')
    (step : ∀ j q w, Inv w →
      (toPMF (h j q w)).bind (fun p => (κ p.2).map (p.1, ·)) = (κ w).bind fun w' => toPMF (h' j q w')) :
    (h.res i).toConv ≈ (h'.res i').toConv := by
  let ν : Vals Ts → PMF (Vals Ts) := fun v => if Inv v then PMF.pure v else PMF.pure v₀
  have hν : ∀ v, Inv v → ν v = PMF.pure v := fun v hv => by simp [ν, hv]
  have hν' : ∀ v, ∃ w, Inv w ∧ ν v = PMF.pure w := fun v => by
    by_cases hv : Inv v
    · exact ⟨v, hv, hν v hv⟩
    · exact ⟨v₀, hv₀, by simp [ν, hv]⟩
  refine res_equiv_of_coupling i h i' h' ν κ ?_ ?_ init ?_
  · conv_rhs => rw [← PMF.bind_pure (toPMF i)]
    exact PMF.bind_congr_support fun v hv => hν v (init_inv v hv)
  · intro j q v
    obtain ⟨w, hw, e⟩ := hν' v
    simp only [e, PMF.pure_bind]
    conv_rhs => rw [← PMF.bind_pure (toPMF (h j q w))]
    refine PMF.bind_congr_support fun p hp => ?_
    rw [hν _ (step_inv j q w hw p hp), PMF.pure_map]
  · intro j q v
    obtain ⟨w, hw, e⟩ := hν' v
    simp only [e, PMF.pure_bind]
    exact step j q w hw

theorem imp_and_split {P A B : Prop} (a : P → A) (b : P → B) : P → A ∧ B := fun h => ⟨a h, b h⟩

/-- `res_equiv_of_inv`, its two step obligations as one: both are about the same `toPMF (h j q w)`,
which `couple_inv` then computes once. -/
theorem res_equiv_of_inv_both (i : Eff (CIface.empty (C := KlPMF)) (Vals Ts))
    (h : CIface.Handler CIface.empty O Ts) (i' : Eff (CIface.empty (C := KlPMF)) (Vals Ts'))
    (h' : CIface.Handler CIface.empty O Ts') (Inv : Vals Ts → Prop) (v₀ : Vals Ts) (hv₀ : Inv v₀)
    (κ : Vals Ts → PMF (Vals Ts'))
    (init_inv : ∀ v ∈ (toPMF i).support, Inv v)
    (init : (toPMF i).bind κ = toPMF i')
    (step : ∀ j q w, Inv w →
      (∀ p ∈ (toPMF (h j q w)).support, Inv p.2) ∧
      (toPMF (h j q w)).bind (fun p => (κ p.2).map (p.1, ·)) = (κ w).bind fun w' => toPMF (h' j q w')) :
    (h.res i).toConv ≈ (h'.res i').toConv :=
  res_equiv_of_inv i h i' h' Inv v₀ hv₀ κ init_inv (fun j q w hw => (step j q w hw).1) init
    (fun j q w hw => (step j q w hw).2)

/-- The lemmas and definitions `fused_simp` computes with, named in full: a name quoted in a macro
would carry its scopes, and `simp` would take it as a term, not as a declaration's equations. -/
def fusedSimpSet : Array Lean.Name := #[
  ``CIface.Handler.besideStack, ``CIface.Handler.stack, ``CIface.Handler.mapPorts,
  ``CIface.Handler.mapAsks, ``CIface.Handler.restrictL, ``Eff.mapAsks, ``Eff.mapAsks_map,
  ``Eff.mapAsks_pure, ``Eff.mapAsks_bind, ``Eff.ask_bind, ``Eff.interp, ``Eff.interp_map, ``Eff.interp_pure,
  ``Eff.pure_eq, ``Eff.query, ``Eff.uniform, ``Vals.append, ``Vals.split, ``List.append_eq,
  ``List.cons_append, ``List.nil_append, ``cast_eq, ``id_eq, ``Sum.map_inl, ``Sum.map_inr,
  ``Sum.map_map, ``Prod.mk.eta, ``Function.comp_def, ``Functor.map_map, ``map_pure, ``bind_pure,
  ``bind_pure_comp, ``pure_bind, ``toPMF_bind, ``toPMF_draw, ``toPMF_map, ``toPMF_pure',
  ``PMF.bind_bind, ``PMF.bind_map, ``PMF.bind_pure, ``PMF.map, ``PMF.map_bind, ``PMF.pure_bind,
  ``PMF.pure_map, ``Option.getD_none, ``Option.getD_some, ``Option.isNone_iff_eq_none,
  ``Option.isSome_eq_false_iff, ``Option.isSome_none, ``Option.isSome_some, ``Option.map_none,
  ``Option.map_some, ``Option.or_some, ``Bool.false_eq_true, ``Bool.not_eq_eq_eq_not,
  ``Bool.not_true, ``Bool.or_false, ``Bool.or_true]

/-- **`fused_simp [N.handler, …]`**: a fused handler's code at a port, computed in the classical
model — its renamings, stacks and casts undone, the handlers `N.handler, …` unfolded, the `PMF`
computation it describes normalised. What `res_equiv_of_coupling`'s equations are proved with. -/
syntax "fused_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| fused_simp $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let ds : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) ←
      fusedSimpSet.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent n):ident)
    `(tactic| simp only [$ds,*, ACLang.castDefeq, reduceCtorEq, ↓reduceIte, $ls,*])

/-- `fused_simp` at a hypothesis, with what reading a support needs. -/
syntax "fused_simp_at " ident (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| fused_simp_at $h $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    let ds : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) ←
      fusedSimpSet.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent n):ident)
    `(tactic| simp only [$ds,*, ACLang.castDefeq, reduceCtorEq, ↓reduceIte, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and, $ls,*] at $h:ident)

open Lean Meta in
/-- The variables of a discriminant `d` that its pattern `p` matches by a constructor: what a stuck
`match` must split to reduce. A pattern variable needs nothing; an `if`, all of its own. -/
partial def needs (d p : Expr) : MetaM (Array FVarId) := do
  if p.isFVar then return #[]
  let .const c _ := (← whnfR p).getAppFn | return #[]
  let some (.ctorInfo ci) := (← getEnv).find? c | return #[]
  let p ← whnfR p
  let d ← whnfR d
  if d.isFVar then return #[d.fvarId!]
  if d.isAppOf c then
    let (ds, ps) := (d.getAppArgs.extract ci.numParams, p.getAppArgs.extract ci.numParams)
    return (← (ds.zip ps).mapM fun (a, b) => needs a b).flatten
  -- an `if`: its condition's variables, and its branches', which it reduces to
  if d.isAppOfArity ``ite 5 then return (collectFVars {} d).fvarIds
  return #[]

open Lean Meta in
/-- What a `match` application needs split: per alternative, its patterns against the discriminants. -/
def matchNeeds (m : MatcherApp) : MetaM (Array FVarId) := do
  let mt ← inferType (mkAppN (.const m.matcherName m.matcherLevels.toList) m.params)
  forallBoundedTelescope mt (some 1) fun motive mt => do
    let mt ← instantiateForall mt m.discrs
    forallBoundedTelescope mt (some m.alts.size) fun alts _ => do
      let mut acc := #[]
      for alt in alts do
        acc := acc ++ (← forallTelescope (← inferType alt) fun _ body => do
          unless body.getAppFn == motive[0]! do return #[]
          return (← (m.discrs.zip body.getAppArgs).mapM fun (d, p) => needs d p).flatten)
      return acc

open Lean Meta in
/-- A variable of a non-recursive inductive type that a `match` or an `if` of `e` is stuck on.
The goal is a DAG with heavy sharing (nested port types), so a subterm is searched once. -/
partial def stuckOn (e : Expr) : StateT (Std.HashSet Expr) MetaM (Option FVarId) := do
  if (← get).contains e then return none
  modify (·.insert e)
  let xs ← (do
    if e.hasLooseBVars then pure #[]
    else if let some m ← matchMatcherApp? e then matchNeeds m
    else if e.isAppOfArity ``ite 5 then pure (collectFVars {} (e.getArg! 1)).fvarIds else pure #[])
  for x in xs do
    if let .const n _ := (← whnf (← x.getType)).getAppFn then
      if let some (.inductInfo i) := (← getEnv).find? n then
        if !i.isRec then return some x
  match e with
  | .app .. => e.getAppArgs.findSomeM? stuckOn
  | .lam _ t b _ | .forallE _ t b _ => return (← stuckOn t).or (← stuckOn b)
  | .letE _ t v b _ => return ((← stuckOn t).or (← stuckOn v)).or (← stuckOn b)
  | .mdata _ b | .proj _ _ b => stuckOn b
  | _ => return none

open Lean Meta Elab Tactic in
/-- **`split_state`**: split the state variable a stuck `match` or `if` of the goal looks at. -/
elab (name := splitState) "split_state" : tactic => withMainContext do
  let some x ← (stuckOn (← instantiateMVars (← getMainTarget))).run' {} | throwError "split_state: nothing is stuck"
  -- the cases keep the variable's name: `s` is `none`, or `some s`
  let n ← x.getUserName
  let alts := (← getConstInfoInduct (← whnf (← x.getType)).getAppFn.constName!).ctors.toArray.map fun _ =>
    ({ varNames := [n] } : AltVarNames)
  replaceMainGoal ((← (← getMainGoal).cases x alts).map (·.mvarId)).toList

/-- **`fused_step [N.handler, …]`**: a step's equation, computed port by port: `fused_simp`, and the
state split where the code looks at it, until nothing is stuck. -/
syntax "fused_step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| fused_step $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| ((try fused_simp [$ls,*]) <;>
      repeat' ((split_state <;> repeat' split_state) <;> try fused_simp [$ls,*])) <;> try rfl)

open Lean Meta Elab Tactic ACLang.Fuse

/-- Split a state of values into its registers, named `ns` in turn. -/
partial def splitVals (g : MVarId) (x : FVarId) (ns : List Name) : MetaM MVarId := g.withContext do
  let t ← whnf (← x.getType)
  if t.isAppOf ``PUnit then
    let #[sub] ← g.cases x | throwError "couple: a state of values"
    return sub.mvarId
  unless t.isAppOf ``Prod do return g
  let (n, ns) := match ns with | n :: ns => (n, ns) | [] => (`x, [])
  let #[sub] ← g.cases x #[{ varNames := [n, `v] }] | throwError "couple: a state of values"
  splitVals sub.mvarId sub.fields[1]!.fvarId! ns

/-- A step's equations: for each port and state, the code computed (`fused_step`). -/
def coupleSteps (hs : Array Ident) (ns : List Name) : TacticM Unit := do
  let g ← getMainGoal
  let (#[j, _, v], g) ← g.introN 3 | throwError "couple: a step equation"
  let gs ← ACLang.splitPort g j
  let gs ← gs.mapM fun g => do
    let some v := (← g.getDecl).lctx.find? v | return g
    splitVals g v.fvarId ns
  setGoals gs
  evalTactic (← `(tactic| all_goals fused_step [$[$hs:ident],*]))

/-- The two step obligations of `couple_inv` as one: the code computed once, then each port's goal split
into its invariant half and its equation half (in that order of goals, as the user proves them). -/
def coupleStepsBoth (hs : Array Ident) (ns : List Name) : TacticM (List MVarId × List MVarId) := do
  coupleSteps hs ns
  let mut inv : Array MVarId := #[]
  let mut eq : Array MVarId := #[]
  for g in ← getGoals do
    setGoals [g]
    try
      evalTactic (← `(tactic| refine imp_and_split ?_ ?_))
      let [a, b] ← getGoals | throwError "couple_inv: a step goal"
      inv := inv.push a; eq := eq.push b
    catch _ => inv := inv.push g
  return (inv.toList, eq.toList)

/-- The constant a term is an application of, as an identifier to unfold. -/
def headIdent (t : Term) : TacticM (Array Ident) := withMainContext do
  let some n := (← Term.elabTerm t none).getAppFn.constName? | return #[]
  return #[mkIdent (`_root_ ++ n)]

/-- Both sides of `W ≈ W'`, fused: `W.q = W'.q` with each side one classical system. -/
def fuseBoth (sys : Array Ident) : TacticM Unit := do
  evalTactic (← `(tactic| rw [← AC.Converter.q_eq_q]))
  let some (_, l, r) := (← whnfR (← getMainTarget)).eq? | throwError "couple: the goal is not `W ≈ W'`"
  let (ls, rs) := (← Term.exprToSyntax l, ← Term.exprToSyntax r)
  evalTactic (← `(tactic| (
    have fuse_l := (show $ls = _ by fuse_q [$[$sys:ident],*])
    have fuse_r := (show $rs = _ by fuse_q [$[$sys:ident],*])
    rw [fuse_l, fuse_r]; clear fuse_l fuse_r)))

/-- **`couple κ [up to ν] [N, …] (with x …)?`** proves two worlds equal, `W ≈ W'`, by the coupling
`κ` from `W`'s state to `W'`'s (up to the normaliser `ν`, `res_equiv_of_coupling`): both worlds are
fused (`fuse_q`, the declarations `N, …` unfolded), and the coupling's equations computed from their
code, port by port, with each state's registers named `x …` and split where the code looks at them.
What is left is the coupling's own mathematics. -/
syntax withPosition("couple " term:max (&" up" &" to " term:max)? " [" ident,* "]"
  (" with" (ppSpace colGt ident)+)?) : tactic

elab_rules : tactic
  | `(tactic| couple $κ $[up to $ν]? [$ids,*] $[with $xs*]?) => do
    let ids := ids.getElems
    let ns := (xs.getD #[]).toList.map (·.getId)
    fuseBoth (← generatedOf ids [``AC.Converter, ``AC.Resource])
    let is ← generatedOf ids [``ACLang.Eff] false true
    let hs := (← generatedOf ids [``ACLang.CIface.Handler] false true) ++ (← headIdent κ) ++
      (← ν.map headIdent |>.getD (pure #[]))
    evalTactic (← `(tactic| congr 1))
    evalTactic (← `(tactic| rw [AC.Converter.q_eq_q]))
    let st := #[mkIdent ``Eff.stackInit, mkIdent ``Vals.append]
    let init ← `(tactic| simp [$[$st:ident],*, $[$is:ident],*, $[$hs:ident],*])
    match ν with
    | some ν =>
      evalTactic (← `(tactic| refine res_equiv_of_coupling _ _ _ _ $ν $κ ?_ ?_ ?_ ?_))
      let [a, b, c, d] ← getGoals | throwError "couple: the coupling's equations"
      setGoals [a]; evalTactic (← `(tactic| try ($init:tactic))); let ra ← getGoals
      setGoals [b]; coupleSteps hs ns; let rb ← getGoals
      setGoals [c]; evalTactic (← `(tactic| try ($init:tactic))); let rc ← getGoals
      setGoals [d]; coupleSteps hs ns; let rd ← getGoals
      setGoals (ra ++ rb ++ rc ++ rd)
    | none =>
      evalTactic (← `(tactic| refine res_equiv_of_coupling' _ _ _ _ $κ ?_ ?_))
      let [a, b] ← getGoals | throwError "couple: the coupling's equations"
      setGoals [a]; evalTactic (← `(tactic| try ($init:tactic))); let ra ← getGoals
      setGoals [b]; coupleSteps hs ns; let rb ← getGoals
      setGoals (ra ++ rb)

/-- **`couple_inv κ on Inv from v₀ [N, …] (with x …)?`** proves two worlds equal, `W ≈ W'`, by the
coupling `κ` on the invariant `Inv` (`res_equiv_of_inv`; `v₀` a state where it holds): as `couple`,
with the obligations that preparation establishes `Inv` and every step keeps it, from the code. -/
syntax withPosition("couple_inv " term:max " on " term:max " from " term:max " [" ident,* "]"
  (" with" (ppSpace colGt ident)+)?) : tactic

elab_rules : tactic
  | `(tactic| couple_inv $κ on $inv from $v₀ [$ids,*] $[with $xs*]?) => do
    let ids := ids.getElems
    let ns := (xs.getD #[]).toList.map (·.getId)
    fuseBoth (← generatedOf ids [``AC.Converter, ``AC.Resource])
    let es ← generatedOf ids [``ACLang.Eff] false true
    let hs := (← generatedOf ids [``ACLang.CIface.Handler] false true) ++ (← headIdent κ) ++ (← headIdent inv)
    evalTactic (← `(tactic| congr 1))
    evalTactic (← `(tactic| rw [AC.Converter.q_eq_q]))
    let st := #[mkIdent ``Eff.stackInit, mkIdent ``Vals.append]
    let init ← `(tactic| fused_simp [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype,
      true_and, forall_exists_index, and_imp, forall_eq, $[$st:ident],*, $[$es:ident],*, $[$hs:ident],*])
    evalTactic (← `(tactic| refine res_equiv_of_inv_both _ _ _ _ $inv $v₀ ?_ $κ ?_ ?_ ?_))
    let [a, b, c, d] ← getGoals | throwError "couple_inv: the coupling's equations"
    setGoals [b]; evalTactic (← `(tactic| try ($init:tactic))); let rb ← getGoals
    setGoals [c]; evalTactic (← `(tactic| try ($init:tactic))); let rc ← getGoals
    setGoals [d]; let (ginv, geq) ← coupleStepsBoth hs ns
    setGoals ([a] ++ rb ++ ginv ++ rc ++ geq)

/-- **`couple_map f [N, …] (with x …)?`** proves two classical converters equal, `C ≈ C'`, by the map
`f` from `C`'s state to `C'`'s (`conv_equiv_of_map`): both fused, the equations computed. -/
syntax withPosition("couple_map " term:max " [" ident,* "]" (" with" (ppSpace colGt ident)+)?) : tactic

elab_rules : tactic
  | `(tactic| couple_map $f [$ids,*] $[with $xs*]?) => do
    let ids := ids.getElems
    let ns := (xs.getD #[]).toList.map (·.getId)
    fuseBoth (← generatedOf ids [``AC.Converter, ``AC.Resource])
    let is ← generatedOf ids [``ACLang.Eff] false true
    let hs ← generatedOf ids [``ACLang.CIface.Handler] false true
    evalTactic (← `(tactic| rw [AC.Converter.q_eq_q]))
    evalTactic (← `(tactic| refine conv_equiv_of_map $f ?_ ?_))
    let [a, b] ← getGoals | throwError "couple_map: the map's equations"
    let st := #[mkIdent ``Eff.stackInit, mkIdent ``Vals.append]
    setGoals [a]; evalTactic (← `(tactic| try simp [$[$st:ident],*, $[$is:ident],*])); let ra ← getGoals
    setGoals [b]; coupleSteps hs ns; let rb ← getGoals
    setGoals (ra ++ rb)

/-- **`by_coupling κ up to ν [N, …] with x …`** proves a perfectly secure claim, `c.statement`:
security from the worlds' equality by the coupling (`couple`, `secure_of_equiv`), availability from
the simulator against the blockers being the ideal's blocker (`couple_map`,
`Secure.available_of_equiv`): a stateless one unless `blocker f` maps the fused state to the blocker's. What is left is the coupling's own mathematics. -/
syntax withPosition("by_coupling " term:max (&" up" &" to " term:max)? " [" ident,* "]"
  (&" blocker " term:max)? (" with" (ppSpace colGt ident)+)?) : tactic

open Lean Meta Elab in
/-- Looks through at most `fuel` unfoldings of a claim's statement for the shape `by_coupling` does not
prove, and names it. -/
partial def claimShapeError (claim : Name) (e : Expr) (fuel : Nat) : MetaM Unit := do
  let some c := e.getAppFn.constName? | return
  if c == ``ACLang.concl then
    throwError "`by_coupling` proves a claim whose protocol has code of its own. `{claim}` is a pipeline \
      claim: it is proved from its steps, by `{claim.getPrefix}.proof h₁ h₂ …` (manual §6), and `by_coupling` \
      proves each step."
  if [``AC.AdvConstructs, ``AC.AdvConstructsAgainst, ``AC.UCAdaptiveConstructs].contains c then
    throwError "`by_coupling` proves claims against a plain adversary (`AC.Constructs`). `{claim}` is \
      adaptive (`{c}`): the fusion tactics do not cover adaptive claims."
  if [``AC.Constructs, ``AC.ConstructsAgainst].contains c || fuel == 0 then return
  let some e' ← withTransparency .all (unfoldDefinition? e) | return
  claimShapeError claim e' (fuel - 1)

open Lean Meta Elab Tactic in
/-- `by_coupling` proves the statement of a plain claim. A claim of another shape is named for what it
is, and what proves it, instead of failing on a side condition of the first step. -/
def checkClaimShape : TacticM Unit := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  claimShapeError (tgt.getAppFn.constName?.getD `_) tgt 8

elab_rules : tactic
  | `(tactic| by_coupling $κ $[up to $ν]? [$ids,*] $[blocker $f]? $[with $xs*]?) => do
    -- availability: the simulator against the blockers is the ideal's blocker; a stateless one by default,
    -- else `f` maps the fused state of the former to the latter's
    checkClaimShape
    let f ← match f with | some f => pure f | none => `(fun _ => PUnit.unit)
    evalTactic (← `(tactic| refine AC.Secure.available_of_equiv (AC.secure_of_equiv _ ?_) ?_))
    let [sec, av] ← getGoals | throwError "by_coupling: the goals of the claim"
    -- what a stateless blocker leaves is nothing; a stateful one's own mathematics follows the claim's
    setGoals [av]; evalTactic (← `(tactic| couple_map $f [$ids,*])); let rav ← getGoals
    setGoals [sec]; evalTactic (← `(tactic| couple $κ $[up to $ν]? [$ids,*] $[with $xs*]?)); let rsec ← getGoals
    setGoals (rsec ++ rav)

end ACClassical.KlPMF
