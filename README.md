# ac-classical

The classical model of the AC DSL: systems computing with probability, specifications written in
[`ac-lang`](../ac-lang) read in the Kleisli category of `PMF` (`model ACClassical.KlPMF`), the tactics
that prove classical claims, and the cost model that measures a distinguisher by the VCVio program it is.

**Status: v0.1.0, experimental.**

## What is here

| Module | Contents |
|---|---|
| `ACClassical.KlPMF` | the model: types and Markov kernels; every type a register, every finite one drawn uniformly |
| `ACClassical.Eff` | classical code in the model is the `PMF` computation it describes (`kernel_res_step`) |
| `ACClassical.Run` | a classical converter, run against a resource, is its code run against it |
| `ACClassical.ToPMF` | `toPMF`, the `PMF` computation of classical code in any model with `ClassicalKernels`: how `ac-quantum` reuses the couplings below |
| `ACClassical.Coupling` | `couple`, `couple_inv`, `couple_map`, `by_coupling`: two classical resources are equal when a kernel between their states commutes with their code (up to a normaliser, or on an invariant) |
| `ACClassical.VCVio.*` | the cost model `vcvQueries` and games, below; imported on its own (`import ACClassical.VCVio`) so that the model alone does not load VCVio |

## VCVio: what is bridged, and what is not

[VCVio](https://github.com/Verified-zkEVM/VCV-io) is a large library (367 files, ~104k lines).
ac-classical uses **8 of its modules** (`EvalDist.{Monad.Basic, TVDist}`; `OracleComp.{ProbComp,
Coercions.Add, Constructions.UniformFinMeasure, QueryTracking.QueryBound.Basic,
SimSemantics.QueryImpl.Constructions, SimSemantics.StateT.StateProjection}`) and adds ~1.3k lines.

| Bridged (`ACClassical.VCVio.*`) | |
|---|---|
| a distinguisher written as a VCVio program, run against any resource | `Basic`, `Denotation` (`obs_denDist`) |
| the cost model `vcvQueries`: a budget is a bound on a program's non-coin queries; its overhead facts | `Cost` |
| converters presented by VCVio code, absorbed into programs; ac-lang's classical code *is* VCVio code | `Absorb`, `Pres`, `Eff` (`runV_toV`) |
| games: identical-until-bad, simulations, resampling; a generated resource accepts as its game | `Game` (`accept_res`) |

| Not bridged | |
|---|---|
| `CryptoFoundations` (signatures, sigma protocols, Fiat–Shamir, encryption, commitments, hardness assumptions) | used directly by an example (`ac-schnorr`), with its own reduction |
| `ProgramLogic`, `StateSeparating` (the nearest relative of AC's resources and converters), `Interaction`, and VCVio's complexity, hash-signature and lattice parts | no bridge |

**What the cost model cannot say.** VCVio charges for queries only; pure Lean code is free, so a
distinguisher brute-forces a discrete logarithm with two queries. A computational assumption (DLog, a PRG)
therefore has **no** true numeric bound `< 1` in this model, and none may be assumed or discharged.
What is true is a reduction's bound; bits of security are read relative to a declared estimate of the best
attack (`@[conjecture]`, display only). See `ACClassical/VCVio/Cost.lean`.

**Forward compatibility.** VCVio is retiring its use of `PMF`/`SPMF` and its evaluation functions
(`probOutput`, `probEvent`, …) in favour of native measures: its `usesRetiredProbability` linter flags
112 of our declarations, recorded as accepted in `scripts/nolints.json`. The model `KlPMF` is the Kleisli
category of Mathlib's `PMF`, which stays; but the bridge (`ACClassical.VCVio.*`) is pinned to VCVio
`v4.34.0` and will need migrating when we move to a VCVio that removes the old API.

## Building

```
./build.sh        # fetches Mathlib's cache on first run, shows only diagnostics
./build.sh test   # the tests: resources, couplings, the VCVio cost model
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first so Lake does not compile Mathlib from source. Requires `ac-lang` and
VCVio (`v4.34.0`, with Mathlib `v4.34.0`).

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).
