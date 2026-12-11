# ac-classical: state, pending work, and what it owes

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. What a model package owes is in
`../ac-core/AGENTS.md` and `../ac-lang/AGENTS.md` (§ Requirements); this file says how ac-classical
meets it, and what is pending.

`../ac-lang/plans/` was dropped in ac-lang's `89bc91c`; a plan named below is read there with
`git show 89bc91c~1:plans/X.md`.

## State

The classical model `ACClassical.KlPMF`: types and Markov kernels, an `AC.Model` (every type a
register, every finite one drawn uniformly), the `Eff` reading (`kernel_res_step`: classical code is
the `PMF` computation it describes), and the `Run` reading of converters (K3).

**The VCVio cost model** (`ACClassical.VCVio`, its own root: importing the model does not load
VCVio). `vcvQueries`: a distinguisher is within `q` when it accepts every world as some VCVio
program asking at most `q` questions does; coins are free. The classes are inhabited
(`denDist_mem`: a program's distinguisher accepts as the program does, `obs_denDist`). Converters
*presented* by VCVio code (`Pres`) are absorbed into programs (`accept_glue`), multiplying questions
(`overhead_vcv`); generated converters and resources, relays, `id`, halves and stacks are presented
(`presWithin_*`, `resPres_*`, all `@[overhead]`), so `#strength … in vcvQueries` owes no overhead on
ac-lang's specifications (`ACClassicalTest/VCVio/Strength.lean`). **Games**
(`ACClassical.VCVio.Game`): VCVio games, identical until bad for games
answering an interface (VCVio's own needs one uniform spec), simulations, resampling; a generated
resource accepts a program as its game does (`accept_res`). This is where computational discharges
are proved: `../ac-schnorr`'s `euf_vcv` (Schnorr's channel, 29 bits at 2^64 queries under a
declared estimate) is the first.

**Couplings** (`ACClassical.Coupling`, `fast-proofs.md` phase 3, 2026-10-24;
Claude): two classical resources are equivalent when a kernel between their states commutes with
their code, up to a normaliser (`res_equiv_of_coupling`, `res_equiv_of_coupling'`). With ac-lang's
fusion (`ACLang.Target.Fuse`) this is a claim's proof: `couple κ
up to ν [N, …]` (two worlds), `couple_map f [N, …]` (two converters, for availability), `by_coupling`
(both, for `c.statement`). They fuse, apply the theorem, split ports (`split_port`) and the state where
the code looks at it (`split_state`, from the `match` patterns), and compute with `fused_simp`; what
is left is the coupling's own mathematics. The pad's claim (`../ac-otp/ACOtp/Lang.lean`): 45.4k
heartbeats, three equations. **On an invariant** (2026-10-24, for ac-schnorr's channel):
`res_equiv_of_inv` (the normaliser `ν` built from an invariant and a state where it holds) and
`couple_inv κ on Inv from v₀ [N, …]`, whose obligations add that preparation establishes `Inv` and
every step keeps it, read from the code (`fused_simp_at h` reads a support hypothesis). *For ac-quantum:* the theorem is stated for `KlPMF`; abstract it over a
class of models whose classical part reads as kernels when its classical registers need it.

## Constraints (do not relitigate)

- **The model's meaning only.** Specifications are written in ac-lang; this package documents what
  they mean classically, in its module headers, and nothing about the language itself.
- **Cost belongs to programs, not morphisms.** `KlPMF` stays the model. A costed Kleisli category is
  not an `AC.Model` (its unit is not terminal); budgets are classes of denotations of VCVio programs
  (`../ac-lang/plans/vcvio-cost.md`).
- **Security in ac-core's terms only**: any bound this package proves is stated as an ac-core
  ε-2-cell against a class (`../ac-lang/plans/security-is-core.md`).
- **No numeric bound on a computational assumption in a query model** (user, 2026-10-23). VCVio
  charges only for queries: pure Lean code is free, so a distinguisher brute-forces a discrete
  logarithm (or inverts a PRG) with two queries. A discharge `Secure (vcvQueries.cls q) X id Y id
  (f q)` of such an assumption with `f q < 1` is *false*, and must never be stated, assumed, or
  taken as a hypothesis. What is true: a reduction's bound (the advantage of an explicit
  distinguisher built from the given one), and bounds against query-bounded programs where the
  secret sits behind an oracle (a random oracle). Bits of security for a computational claim are
  read *relative to* a declared estimate of the best attack (ac-lang `@[conjecture]`, display only).

## Pending

- **`toPMF` is defined once, for any model** (2026-11-05, user's decision): `ACClassical/ToPMF.lean` has the
  generic `toPMF`, its simp lemmas, the class `ClassicalKernels C` (one field: the coupling theorem) and the
  generic `res_equiv_of_coupling`/`res_equiv_of_coupling'`; `KlPMF` re-exports the names (`export` in
  `Eff.lean`) and is an instance (`Coupling.lean`); `couple`, `couple_map`, `by_coupling` use the generic
  theorems, so they serve any instance (ac-quantum's `QSys` is the second: the pad, unchanged, 44k
  heartbeats). Not generalised: `couple_inv` (uses `res_equiv_of_inv_both`, kernels), and `toPMF`-level
  lemmas about `Eff.interp` etc. in ac-schnorr (still KlPMF's, fine).

- **VCVio is retiring the `PMF` API** (found 2026-10-31 by its `usesRetiredProbability` linter, which
  runs in this package because it imports VCVio): 112 declarations of the model, `Eff`, `Run` and the
  bridge mention `PMF` and are recorded in `scripts/nolints.json`. Pinned to VCVio `v4.34.0`
  (`98dc108`); moving to a later VCVio means migrating the bridge, and probably the model's `toPMF`
  readings, to native measures. Decide with the user before bumping VCVio.

- **ac-schnorr's claims are proved** (`../ac-schnorr/AGENTS.md`, 2026-10-24): `sig_scheme_secure`
  by `couple`, `authenticate_secure` by `couple_inv` and two lazy-sampling hybrids. Candidates to
  move here when a second example needs them: ac-schnorr's `Proofs/Lazy.lean` (lazy sampling
  commutes; `toPMF_interp_lazy`, `toPMF_interp_empty`). Its findings F12 (`split_state` leaves list
  registers), F13 (`simp` misses lemmas whose `CanHold` instances are fixed) and F14 (`couple_inv`
  costs 129k heartbeats on a world of nine components; 2026-10-31: `authenticate`'s availability is 135k
  after `split_state` searching each subterm once, the two step obligations computed once
  (`res_equiv_of_inv_both`, `coupleStepsBoth`), and `fuse_q`'s proof abstraction; of it ~50k is
  `init_inv`'s default `simp`, replaced on 2026-11-02 by `fused_simp` with the support lemmas: 85k in all) concern
  this package.
- **`by_coupling` and a stateful ideal blocker** (fixed 2026-11-02): `blocker f` maps the fused state of the
  simulator against the real blocker to the ideal blocker's; without it the map is the stateless one. What a
  stateful blocker leaves is its own mathematics, after the claim's goals (`ACClassicalTest/Coupling.lean`,
  `wfwd_holds`). Needed a lemma, `Eff.mapAsks_pure` (`ACLang.Target.Fuse.Rename`).

- **A bound that holds only within a budget** (2026-11-03, `ACClassicalTest/VCVio/Lock.lean`): a PIN lock, `q/|F|`
  within `q` questions (`lock_vcv`, proved by a sum over PINs), two questions telling it from the ideal for certain
  (`not_universal`), and a pipeline over it priced by `#strength` through an assumption and its discharge. It did not
  need the `within M` claim syntax (`../ac-lang/plans/security-is-core.md`, subtask 7).
- **Shapes `by_coupling` covers** (2026-11-02): a plain claim, `c || c'` and `c ^ n` steps proved by `.proof` from
  their parts. A pipeline claim or an adaptive claim is refused by name (`checkClaimShape`), with what proves it
  (`ACClassicalTest/Coupling.lean`, `section shapes`/`adaptive`). Not probed: quantum components, hand-written
  converters in a world (`fuse_q`'s "fold did not finish"; tests belong to `ACLangTest`, B4).

- **VCVio**: `../ac-lang/plans/vcvio-cost.md`, all subtasks landed (2026-10-23/24; the design
  differs from the plan where noted there). Next, when an example needs them: per-port budgets
  (ac-lang first), a weighted cost model. The dependency (subtask 1):
  VCVio `v4.34.0` (`98dc108`, an annotated tag) with PolyFun and cslib, required from git by the lakefile
  (same Mathlib `5ed2965`). Clean `./build.sh test`: 29 s. A fresh checkout builds VCVio once, for every
  package.
- **The bare model depends on the language** (ac-otp finding): `ACClassical/KlPMF.lean` imports
  `ACLang.Target.Classical` for the `Uniform`/`Classical`/`CanHold` instances, so anything that
  wants only the model builds ac-lang. Possible fix: the model in a file importing only `AC` and
  Mathlib, with the ac-lang instances in a second file. Decide with the user together with
  `vcvio-cost.md`'s question 2 (where VCVio lives).

- **From ac-otp** (2026-10-22; `../ac-otp/AGENTS.md`, findings K1–K3):
  - *A morphism-level normal form* (K1). Only kernel-level `simp` lemmas exist. ac-otp's
    `Run.lean` §det (~80 lines: structure maps and whiskerings as `det`, `det`/`ofKernel`
    composition, `unifK` as an `ofKernel`, `det_ext`, `ofKernel_ext`, the `det_norm` tactic) collapses
    a deterministic step to one `det`, closed by `rfl`. Candidate to move here.
  - *Leaves must be reducible* (K2): `kernel_det`, `PMF.pure_bind` and the `det` lemmas fail silently
    when a type mentions the state of a semireducible definition. Document it with K1.
  - *No reading of a classical converter* (K3). **Landed** (2026-10-23, `623e955`):
    `ACClassical/Run.lean`, `runE` and `kernel_run_answer` with `run_answer`, `res_step`,
    `res_init`, `close_init`, `close_answer`, and `runE_ask` (result type free, so it matches
    generated code). The `Run.lean` tactics (K1) stay in ac-otp.
  - *Register carriers block `simp`* (ac-otp L4): `PMF.pure_map`, `PMF.pure_bind`,
    `kernel_ofKernel` and `cast_eq` do not fire on values typed by `(reg KlPMF X).carrier` and need
    `erw`. Find why (the register instance chain from `Classical`/`CanHold`?) and fix it here.
    *(2026-10-23: the end-to-end proof of the pad, ac-otp `Lang.lean`, needed no `erw`; the misses
    are more likely `simp` lemmas whose type indices are projections, as ac-lang's `AGENTS.md`
    records for `runE_query`. Not investigated further.)*

## Checking work

`./build.sh test` (exits non-zero on failure), then `../ac-core/scripts/stack.sh`.
Build only through `build.sh` (diagnostics only, at most 80 lines): never raw `lake build`, whose full log floods the context. A one-file check (`lake env lean F.lean`) goes through `2>&1 | head -40`.
