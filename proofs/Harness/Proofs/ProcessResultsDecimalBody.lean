import Harness.Proofs.ProcessResultsDecimalTransfer
import Harness.Proofs.ProcessResultsDecimalDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

open ServiceElf.Http (decimal)

def bodyWrites (root : CPU) (j : Nat) :=
  (Spills root 6 j ∧ j + 24 < (stackPtr root).toNat) ∨ updates j

def signedWork : List Reg := 3 :: work

def Lift : Prop :=
  ∀ {s t : CPU} {xs : Bytes} {P : Nat → Prop}, Accum s xs →
    Changed s.external t.external P → (∀ j, P j → 0x100030200 ≤ j) → Accum t xs

structure Body (root s t : CPU) (c : Region) (pc : Nat) (out : Bytes) (regs : List Reg) : Prop where
  path : ToolsTrace.LocalPath c s t
  site : Binary.Site c t pc
  buf : Accum t out
  writes : Changed s.external t.external (bodyWrites root)
  keep : Keep s t regs

theorem endPointer {s root : CPU} (room : ToolsShared.Room root)
    (bp : (gpr s 5).toNat + 16 = (stackPtr root).toNat) :
    (gpr s 5 + (-11#64)).toNat + 27 = (stackPtr root).toNat := by
  unfold ToolsShared.Room at room
  rw [← BitVec.sub_eq_add_neg,sub_nat (by change 11 ≤ _; omega)]
  change (gpr s 5).toNat - 11 + 27 = _
  omega

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
