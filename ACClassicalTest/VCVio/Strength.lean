/-
# How strong a claim is, in the VCVio queries model

A bell that rings, a protocol passing rings through, a claim whose error is an assumption's at a
reduction, and a pipeline of it. Every converter absorbed into a distinguisher is presented by VCVio
code, so `#strength` in `vcvQueries` owes no overhead; the assumption is discharged in the model.
-/
import ACLang
import ACClassical.VCVio.Cost

open AcSpec ACLang ACClassical.VCVio

noncomputable section

namespace ACClassicalTest.VCVioStrength

model ACClassical.KlPMF

resource BELL where
  -- A bell either party can ring; Eve hears how often it rang.
  interface A : Ring => Rung
  interface B : Ring => Rung
  interface E : Count => Rang Nat
  state rung : Nat := 0
  rule ring (i in {A, B}): on i.Ring do rung := rung + 1
                                        reply i.Rung
  rule count: on E.Count do reply E.Rang rung

blocking quiet for E of BELL := skip

protocol ring where
  assumes bell : BELL
  builds  bell : BELL
  converter alice at A :=
    on out.Ring =>
      bell.Ring
      reply out.Rung
  converter bob at B :=
    on out.Ring =>
      bell.Ring
      reply out.Rung

assumption same_bell : eps := BELL ~[eps] BELL

claim ring_eps : [ bell : BELL ] -[ ring, eps via rho ]-> bell : BELL
where
  simulator sim := skip
  reduction rho to [ game : BELL ] :=
    on out.bell.A.Ring =>
      game.A.Ring
      reply out.bell.A.Rung
    on out.bell.B.Ring =>
      game.B.Ring
      reply out.bell.B.Rung
    on out.E.Count =>
      n <- game.E.Count
      reply out.E.Rang n

claim ring_again : [ bell : BELL ] -[ ring, 0 ]-> bell : BELL
where
  simulator sim := skip

protocol twice := ring_eps ; ring_again
claim twice_secure : [ bell : BELL ] -[ twice ]-> bell : BELL

/-- A bound on `eps` in the model: `BELL` is its own ideal against the programs within `q`, within
`q / 2^128` (it is within `0`; the weaker bound shows how the overheads compose). -/
@[discharges same_bell] theorem same_bell_vcv :
    ∀ q, AC.Secure (vcvQueries.cls q) BELL (AC.Converter.id _) BELL (AC.Converter.id _)
      fun _ => (q : ℝ) / 2 ^ 128 :=
  fun _ => secure_id_iff.2 fun D _ => by simp; positivity

-- The reduction asks one question per question: the bound is the assumption's, at the same budget.
/--
info: strength of ring_eps
  in vcvQueries
    security      b ↦ ↑b / 2 ^ 128
    availability  b ↦ 0
    at b = 2 ^ 64: security 2^-64 (64 bits), availability 0: perfect, in floating point
-/
#guard_msgs in
#strength ring_eps in vcvQueries at b := 2 ^ 64

-- Through a pipeline, the first step's error is at the distinguisher with the second step's
-- protocol absorbed: every converter on the way is presented, and nothing is owed.
/--
info: strength of twice_secure
  in vcvQueries
    security      b ↦ ↑b / 2 ^ 128
    availability  b ↦ 0
    at b = 2 ^ 64: security 2^-64 (64 bits), availability 0: perfect, in floating point
-/
#guard_msgs in
#strength twice_secure in vcvQueries at b := 2 ^ 64

strength twice_secure in vcvQueries

/--
info: 'ACClassicalTest.VCVioStrength.twice_secure.strength' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms twice_secure.strength

end ACClassicalTest.VCVioStrength
