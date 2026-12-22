import Harness.Proofs.ProcessCoreSitesHelpers

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites
open JobChannel.Controller

private def mask : List Nat → Nat
  | [] => 0
  | i :: rest => 2 ^ i ||| mask rest

private theorem Group.of_bit {xs : List Nat} (sites : Group xs) (off : Nat)
    (bit : (mask xs).testBit off = true) : At off := by
  induction sites with
  | nil => simp [mask] at bit
  | cons head _ ih =>
    rw [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at bit
    rcases bit with rfl | bit
    · exact head
    · exact ih bit

private def offsets : List Nat :=
  jumpOffsets ++ stackOffsets ++ memoryOffsets ++ moveOffsets ++ aluOffsets ++ logicOffsets ++
    miscOffsets

set_option maxHeartbeats 8000000 in
private theorem coverage :
    (List.range 3168).all (fun i => Compiled.width i == 0 || (mask offsets).testBit i) = true := by
  kernel_rfl

theorem of_groups (jump : JumpSites) (stack : StackSites) (memory : MemorySites)
    (move : MoveSites) (alu : AluSites) (logic : LogicSites) (misc : MiscSites)
    {off : Nat} (lt : off < 3168) (nonempty : Compiled.width off ≠ 0) : At off := by
  have all : Group offsets :=
    (((((Group.append jump stack).append memory).append move).append alu).append logic).append misc
  have bit := List.all_eq_true.mp coverage off (List.mem_range.mpr lt)
  rw [Bool.or_eq_true,beq_iff_eq] at bit
  exact all.of_bit off (bit.resolve_left nonempty)

end JobChannel.HTTPS.Agent.ProcessCore.Sites
