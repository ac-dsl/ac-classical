/-
# ac-classical — the classical model of the AC DSL

Systems computing with probability: specifications written in ac-lang, read in the Kleisli category
of `PMF` (`model ACClassical.KlPMF`).

| Module | Contents |
|---|---|
| `ACClassical.ToPMF` | classical code is a `PMF` computation, in any model (`toPMF`); a model whose classical resources read as kernels (`ClassicalKernels`) is served by the coupling theorem and tactics |
| `ACClassical.KlPMF` | the model: types and Markov kernels; every type a register, every finite one drawn uniformly |
| `ACClassical.Eff` | classical code there is the `PMF` computation it describes (`kernel_res_step`) |
| `ACClassical.Run` | a classical converter, run against a resource, is its code run against it (`kernel_run_answer`) |
| `ACClassical.Coupling` | two classical resources are equivalent when a kernel between their states commutes with their code (`res_equiv_of_coupling`); the proof of a claim, but its mathematics (`couple`, `couple_map`) |
| `ACClassical.VCVio` | the cost model: distinguishers written as VCVio programs, counted in queries (`vcvQueries`); imported on its own |
-/
import ACClassical.ToPMF
import ACClassical.KlPMF
import ACClassical.Eff
import ACClassical.Run
import ACClassical.Coupling
