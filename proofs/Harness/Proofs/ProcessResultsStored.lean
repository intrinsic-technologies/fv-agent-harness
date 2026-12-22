import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsTrace
import X86Proofs.Instructions.Add.Generated.MR.Triple

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (putCode putFound)
open Controller (word natWord)

variable {s t : CPU} {off count : Nat}

theorem storedLength (h : Loaded s.external) (x : Word) :
    Resident (memStore s.external 0x10000c008 x) 0x10000c008 (le32 x.toNat) := by
  intro i lt
  have area : Area 0x10000c008 8 := by unfold Area; decide
  change i < 4 at lt
  have hit := memStore_read_self s.external 0x10000c008 x (by decide) (h.area _ _ area)
    (area_low area) i (show i < 8 by omega)
  refine hit.trans (congrArg some ?_)
  unfold storedByte
  rw [Nat.shiftRight_eq_div_pow]
  match i with
  | 0 => rw [Nat.mul_zero,Nat.pow_zero,Nat.div_one]; rfl
  | 1 | 2 | 3 => rfl
  | _+4 => omega

theorem afterCount {pc len : Nat} (mem : Loaded s.external)
    (w : ToolsTrace.PutBlock s t pc 0x10000c008 (word len)) (fits : len ≤ 16384) :
    Changed s.external t.external (SpanAt 0x10000c008 8) ∧
    memLoad t.external 0x10000c008 64 = word len ∧
    Resident t.external 0x10000c008 (le32 len) := by
  have delta : Changed s.external (memStore s.external 0x10000c008 (word len))
      (SpanAt 0x10000c008 8) := change s.external 0x10000c008 (word len) (by decide)
  have value := mem.self 0x10000c008 (word len) (by unfold Area; decide) (by decide) (by decide)
  have size := storedLength mem (word len)
  have eq : (word len).toNat = len := natWord (by omega)
  rw [eq] at size
  exact ⟨w.mem.symm ▸ delta, (congrArg (fun m : Mem => memLoad m 0x10000c008 64) w.mem).trans value,
    w.mem.symm ▸ size⟩

end JobChannel.HTTPS.Agent.ProcessResults
