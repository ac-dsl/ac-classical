/-
# Couplings prove generated claims

The proof tactics of `ACClassical.Coupling` on claims written in the language: `by_coupling` fuses
both worlds, applies the coupling, and leaves the claim's own mathematics. Two shapes, each proved
at the default heartbeat limit, which is the guard against a regression in what they cost:

* a **wide step**: the sum of two uniform keys is a uniform key (the coupling splits the key);
* a **stateful forwarder**: a protocol that forwards every question to a resource with two fields
  is that resource (the identity coupling).

`couple_inv` (an invariant over a stateful world) is exercised by `../ac-schnorr`'s
`authenticate_secure`, which `ac-core/scripts/stack.sh` builds.
-/
import ACLang
import ACClassical.Coupling

open AcSpec ACLang ACClassical.KlPMF

noncomputable section

namespace ACClassicalTest.Coupling

model ACClassical.KlPMF

section sum

variable (G : Type) [AddCommGroup G] [Fintype G] [Nonempty G]

resource KEY (K : Type) where
  interface A : Read => Value K
  interface B : Read => Value K
  state k : K <-$ uniform K
  rule read (i in {A, B}): on i.Read do reply i.Value k

protocol sum where
  assumes k1 : KEY G
  assumes k2 : KEY G
  builds  out : KEY G

  converter sA at A :=
    on out.Read =>
      a1 <- k1.Read
      a2 <- k2.Read
      reply out.Value (a1 + a2)

  converter sB at B :=
    on out.Read =>
      a1 <- k1.Read
      a2 <- k2.Read
      reply out.Value (a1 + a2)

claim sum_secure : [ k1 : KEY G, k2 : KEY G ] -[ sum, 0 ]-> out : KEY G
where
  simulator sim := skip

/-- The coupling, from the ideal key to the real pair: the first key is uniform, the second the rest. -/
def κ : G × PUnit → PMF (G × G × PUnit)
  | (k, _) => (PMF.uniformOfFintype G).map fun k1 => (k1, k - k1, ⟨⟩)

/-- **The sum of two uniform keys is a uniform key.** -/
theorem sum_holds : sum_secure.statement G := by
  by_coupling (κ G) [KEY, sum, sum_secure] with k
  · simp only [κ, PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun k1 => ?_)
    exact bind_uniform_equiv (Equiv.subRight k1) (fun a => PMF.pure (k1, a, PUnit.unit))
  all_goals simp

end sum

section forward

variable (G : Type)

resource REG (M : Type) where
  interface A
    Set1 M => Done1
    Get1 => Val1 (Option M)
    Set2 M => Done2
    Get2 => Val2 (Option M)
  state f1 : Option M := none
  state f2 : Option M := none
  rule set1: on A.Set1 m do f1 := some m
                            reply A.Done1
  rule get1: on A.Get1 do reply A.Val1 f1
  rule set2: on A.Set2 m do f2 := some m
                            reply A.Done2
  rule get2: on A.Get2 do reply A.Val2 f2

protocol fwd where
  assumes r : REG G
  builds  out : REG G

  converter fa at A :=
    on out.Set1 m =>
      r.Set1 m
      reply out.Done1
    on out.Get1 =>
      v <- r.Get1
      reply out.Val1 v
    on out.Set2 m =>
      r.Set2 m
      reply out.Done2
    on out.Get2 =>
      v <- r.Get2
      reply out.Val2 v

claim fwd_secure : [ r : REG G ] -[ fwd, 0 ]-> out : REG G
where
  simulator sim := skip

/-- **Forwarding is the identity**: the coupling is the state itself. -/
theorem fwd_holds : fwd_secure.statement G := by
  by_coupling (fun s => PMF.pure s) [REG, fwd, fwd_secure] with s

end forward

end ACClassicalTest.Coupling
