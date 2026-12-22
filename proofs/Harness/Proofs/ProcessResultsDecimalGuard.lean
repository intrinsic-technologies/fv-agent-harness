import Harness.Proofs.ProcessResultsDecimalBody
import Harness.Proofs.ProcessResultsDecimalLength
import Harness.Proofs.ProcessResultsDecimalGuardSpec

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

open Harness.Spec.Headline

variable {s t root : CPU} {c : Region} {pc : Nat}

abbrev Safe := ProcessTools.Path ProcessTools.OffGate

theorem early (lt : s.RIP.toNat < 0x1000018d9) : ProcessTools.OffGate s := by
  constructor
  · intro eq
    rw [eq] at lt
    exact (by decide : ¬ ToolIO.toolArgsReturnPC.toNat < 0x1000018d9) lt
  · intro eq
    rw [eq] at lt
    exact (by decide : ¬ ToolIO.dispatchPC.toNat < 0x1000018d9) lt

theorem off (ip : s.RIP = pcAt pc) (lt : (pcAt pc).toNat < 0x1000018d9 := by decide) :
    ProcessTools.OffGate s := early (by rw [ip]; exact lt)

theorem safePath (p : ToolsTrace.LocalPath c s t)
    (end_ : (pcAt c.base).toNat + c.bytes.length ≤ 0x1000018d9 := by decide) : Safe s t := by
  induction p with
  | nil => exact .nil _
  | cons inCode step _ ih => exact .cons (early (Nat.lt_of_lt_of_le inCode.2 end_)) step ih

theorem safeRoute (p : Safe s t) : Route s t := by
  induction p with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

structure Done (root s t : CPU) (c : Region) (pc : Nat) (out : Bytes) (regs : List Reg) : Prop where
  path : Safe s t
  site : Binary.Site c t pc
  buf : Accum t out
  writes : Changed s.external t.external (bodyWrites root)
  keep : Keep s t regs

theorem outside {m m' : Mem} (d : Changed m m' (bodyWrites root))
    (x : Word) (lo : 0x103ef0000 ≤ x.toNat) (hi : x.toNat+8 ≤ 0x103ff0000)
    (slot : (stackPtr root).toNat ≤ x.toNat + 24) :
    memLoad m' x 64 = memLoad m x 64 := by
  have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have data : replyBufferAddr.toNat = 0x10002c200 := rfl
  exact d.load _ _ (by omega) (by unfold bodyWrites updates SpanAt; intros; omega)

theorem frame {m m' : Mem} (d : Changed m m' (bodyWrites root)) :
    Changed m m' (libraryWrites root) := by
  exact d.widen (fun _ h => h.imp And.left id)

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
