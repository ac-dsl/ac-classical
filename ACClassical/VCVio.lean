/-
# The classical cost model, from VCVio

Distinguishers of the classical model written as VCVio programs, and what they cost. Imported on its
own (`import ACClassical.VCVio`), so that what needs only the model does not load VCVio.

| Module | Contents |
|---|---|
| `ACClassical.VCVio.Basic` | a VCVio program asking an interface, run against any resource (`runV`); coin programs' distributions are VCVio's (`evalDist_singleton`) |
| `ACClassical.VCVio.Denotation` | a program is a distinguisher, accepting each world as the program does (`obs_denDist`) |
| `ACClassical.VCVio.Absorb` | converters presented by code (`Pres`); absorbing one commutes with writing in VCVio (`accept_glue`) and multiplies questions |
| `ACClassical.VCVio.Eff` | classical code is VCVio code (`runV_toV`): generated converters and resources are presented |
| `ACClassical.VCVio.Pres` | the identity, relays, halves and stacks of presented converters are presented |
| `ACClassical.VCVio.Cost` | the cost model `vcvQueries`, its overheads (`@[overhead]`), and what it cannot say |
| `ACClassical.VCVio.Game` | games written in VCVio: identical until bad, simulations, resampling; a generated resource accepts as its game (`accept_res`) |
-/
import ACClassical.VCVio.Cost
import ACClassical.VCVio.Game
