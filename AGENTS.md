# ac-classical: state, pending work, and what it owes

For agents picking up work on the AC stack. The working rules for every package are in
`../ac-core/AGENTS.md` (§ Working on the stack); read them first. What a model package owes is in
`../ac-core/AGENTS.md` and `../ac-lang/AGENTS.md` (§ Requirements); this file says how ac-classical
meets it, and what is pending.

## State

The classical model `ACClassical.KlPMF`: types and Markov kernels, an `AC.Model` (every type a
register, every finite one drawn uniformly), and the `Eff` reading (`kernel_res_step`: classical
code is the `PMF` computation it describes). No cost model and no VCVio yet.

## Constraints (do not relitigate)

- **The model's meaning only.** Specifications are written in ac-lang; this package documents what
  they mean classically, in its module headers, and nothing about the language itself.
- **Cost belongs to programs, not morphisms.** `KlPMF` stays the model. A costed Kleisli category is
  not an `AC.Model` (its unit is not terminal); budgets are classes of denotations of VCVio programs
  (`../ac-lang/plans/vcvio-cost.md`).
- **Security in ac-core's terms only**: any bound this package proves is stated as an ac-core
  ε-2-cell against a class (`../ac-lang/plans/security-is-core.md`).

## Pending

- **VCVio**: denotation bridge, cost models, overheads, assumption discharges —
  `../ac-lang/plans/vcvio-cost.md`, subtasks 2–9. The dependency landed (subtask 1, 2026-10-23):
  VCVio `v4.34.0` (`98dc108`) with PolyFun and cslib, copied built from `../AC_DSL/.lake/packages`
  into the shared `packagesDir` (same Mathlib `5ed2965`, same shared revisions). Clean
  `./build.sh test`: 23 s before, 29 s after (the VCVio modules imported are replayed, not
  rebuilt). A fresh checkout builds VCVio once, for every package.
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
