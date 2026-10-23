/-
# The VCVio bridge holds on the standard axioms

The bridge's headline theorems: soundness (a program's distinguisher accepts as the program does),
absorption (absorbing a presented converter is writing it into the program), the overhead it costs,
and the classes being inhabited. `ACClassicalTest.VCVio.Strength` uses them on a specification.
-/
import ACClassical.VCVio

open ACClassical.VCVio

/-- info: 'ACClassical.VCVio.obs_denDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms obs_denDist

/-- info: 'ACClassical.VCVio.accept_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accept_glue

/-- info: 'ACClassical.VCVio.overhead_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms overhead_vcv

/-- info: 'ACClassical.VCVio.denDist_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms denDist_mem

/-- info: 'ACClassical.VCVio.presWithin_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms presWithin_comp

/-- info: 'ACClassical.VCVio.presWithin_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms presWithin_conv

/-- info: 'ACClassical.VCVio.accept_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accept_res

/-- info: 'ACClassical.VCVio.adv_le_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms adv_le_flag
