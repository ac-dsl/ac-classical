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

- **VCVio**: dependency, denotation bridge, cost models, overheads, assumption discharges —
  `../ac-lang/plans/vcvio-cost.md`, subtasks 1–9. Record the clean build time before and after
  adding VCVio here.
- **The bare model depends on the language** (ac-otp finding): `ACClassical/KlPMF.lean` imports
  `ACLang.Target.Classical` for the `Uniform`/`Classical`/`CanHold` instances, so anything that
  wants only the model builds ac-lang. Possible fix: the model in a file importing only `AC` and
  Mathlib, with the ac-lang instances in a second file. Decide with the user together with
  `vcvio-cost.md`'s question 2 (where VCVio lives).

## Checking work

`./build.sh test` (exits non-zero on failure), then `../ac-core/scripts/stack.sh`.
