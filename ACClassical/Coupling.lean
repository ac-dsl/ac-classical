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

/-- The lemmas and definitions `fused_simp` computes with, named in full: a name quoted in a macro
would carry its scopes, and `simp` would take it as a term, not as a declaration's equations. -/
def fusedSimpSet : Array Lean.Name := #[
  ``CIface.Handler.besideStack, ``CIface.Handler.stack, ``CIface.Handler.mapPorts,
  ``CIface.Handler.mapAsks, ``CIface.Handler.restrictL, ``Eff.mapAsks, ``Eff.mapAsks_map,
  ``Eff.mapAsks_bind, ``Eff.ask_bind, ``Eff.interp, ``Eff.interp_map, ``Eff.interp_pure,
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
    `(tactic| simp only [$ds,*, ACLang.cast_defeq, reduceCtorEq, ↓reduceIte, $ls,*])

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
/-- A variable of a non-recursive inductive type that a `match` or an `if` of `e` is stuck on. -/
partial def stuckOn (e : Expr) : MetaM (Option FVarId) := do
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
elab "split_state" : tactic => withMainContext do
  let some x ← stuckOn (← instantiateMVars (← getMainTarget)) | throwError "split_state: nothing is stuck"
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

/-- Split a port down to its tags: sums, then the tags of each face; an empty face closes. -/
partial def splitPort (g : MVarId) (x : FVarId) : MetaM (List MVarId) := g.withContext do
  let .const n _ := (← whnf (← x.getType)).getAppFn | return [g]
  let some (.inductInfo i) := (← getEnv).find? n | return [g]
  if i.isRec || i.numIndices > 0 then return [g]
  let nm ← x.getUserName
  let subs ← g.cases x (i.ctors.toArray.map fun _ => ({ varNames := [nm] } : AltVarNames))
  subs.toList.flatMapM fun sub =>
    if h : sub.fields.size = 1 then splitPort sub.mvarId sub.fields[0].fvarId! else pure [sub.mvarId]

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
  let gs ← splitPort g j
  let gs ← gs.mapM fun g => do
    let some v := (← g.getDecl).lctx.find? v | return g
    splitVals g v.fvarId ns
  setGoals gs
  evalTactic (← `(tactic| all_goals fused_step [$[$hs:ident],*]))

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
the simulator against the blockers being the ideal's blocker, a stateless one (`couple_map`,
`Secure.available_of_equiv`). What is left is the coupling's own mathematics. -/
syntax withPosition("by_coupling " term:max (&" up" &" to " term:max)? " [" ident,* "]"
  (" with" (ppSpace colGt ident)+)?) : tactic

macro_rules
  | `(tactic| by_coupling $κ $[up to $ν]? [$ids,*] $[with $xs*]?) =>
    `(tactic| (refine AC.Secure.available_of_equiv (AC.secure_of_equiv _ ?_) ?_
               rotate_left
               · couple_map (fun _ => PUnit.unit) [$ids,*]
               couple $κ $[up to $ν]? [$ids,*] $[with $xs*]?))

end ACClassical.KlPMF
