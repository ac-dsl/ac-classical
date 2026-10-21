/-
# Resources mean what they say, in the classical model

What a step of a resource does is read off by one theorem (`kernel_res_step`) and a Lean
computation, never by unfolding generated morphisms.
-/
import ACLang
import ACClassical

open AcSpec ACLang ACClassical.KlPMF

noncomputable section

namespace ACClassicalTest.Resource

model ACClassical.KlPMF

resource COIN where
  -- A coin, flipped once, then shown as often as asked.
  interface A : Look => Face Bool
  state face : Bool <-$ uniform Bool
  state shown : Fin 3 := 0
  rule look: on A.Look do
    shown := if shown = 2 then 2 else shown + 1
    reply A.Face face

resource WIRE (T : Type) where
  -- An insecure wire: Alice puts items on it; Eve reads everything on it and
  -- decides what reaches Bob's inbox.
  interface A : Put T => Done
  interface B : Take => Got (Option T)
  interface E
    Read     => Wire (List T)
    Inject T => Done
  state wire  : List T := []
  state inbox : List T := []
  rule put:    on A.Put x do wire := wire push x
                             reply A.Done
  rule read:   on E.Read do reply E.Wire wire
  rule inject: on E.Inject x do inbox := inbox push x
                                reply E.Done
  rule take:
    on B.Take
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       reply B.Got (some x)

unseal COIN.res COIN.handler in
/-- Asked from a known state, the coin shows its face, and counts. Generated definitions are
irreducible: looking inside one is said, `unseal`. -/
example (b : Bool) (k : Fin 3) :
    kernel (COIN.res.step (.inl .Look)) ((), (b, (k, ()))) =
      PMF.pure (b, (b, ((if k = 2 then 2 else k + 1), ()))) := by
  refine (kernel_res_step COIN.init COIN.handler (.inl .Look) () (b, (k, ()))).trans ?_
  simp [COIN.handler, PMF.pure_bind]
  rfl

unseal WIRE.res WIRE.handler in
/-- Bob takes the first item of a nonempty inbox. -/
example (w : List Nat) (x : Nat) (xs : List Nat) :
    kernel ((WIRE.res Nat).step (.inl (.inr .Take))) ((), (w, ((x :: xs), ()))) =
      PMF.pure (some x, (w, (xs, ()))) := by
  refine (kernel_res_step (WIRE.init Nat) (WIRE.handler Nat) (.inl (.inr .Take)) () (w, ((x :: xs), ()))).trans ?_
  simp [WIRE.handler, PMF.pure_bind]
  rfl

end ACClassicalTest.Resource

end
