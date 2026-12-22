import Harness.Proofs.ServiceElfBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (pushFrameStep textEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word} {xs : Bytes} {vs : List Word}

open ToolsArgs (CStringAt)

def strCode : Region := ⟨0x1f3,[0x80,0x7c,0x16,1,0,0x48,0x8d,0x52,1,0x75,0xf5]⟩

omit [Bindings] in
theorem strPin : strCode.found image := sectionAt (by decide +kernel)

variable [DataModel σ] {k : Nat}

theorem Appended.append {pre : Bytes} (a : Appended s t ra d base used xs n)
    (space : Space s d base used cap xs) (r : Resident s.external base pre)
    (length : pre.length = used.toNat) : Resident t.external base (pre ++ xs) := by
  obtain ⟨b,c,spill,payload,len⟩ := a.patch
  obtain ⟨atDst,_,_,high,_⟩ := space.ranges
  have baseLo := space.lower
  have small := (used+base).isLt
  have old := spill.higher r (by omega) (by omega)
  have prior := payload.resident old (by omega) (by omega)
  refine (len.resident prior (by omega) (Nat.le_of_lt (d+8).isLt)).append ?_
  rw [bump,length,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm]
  exact a.bytes

theorem Space.move {lo hi : Nat} (a : Space s d base used cap xs)
    (ch : Binary.Change s t lo hi) (ptr : gpr t 7 = d)
    (below : hi ≤ base.toNat) (before : (stackPtr t).toNat + 8 ≤ base.toNat) :
    Space t d base used cap xs := by
  have limit := a.loadBase.low
  have room : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  have end8 := a.ranges.2.1
  have end16 : (d+16).toNat = d.toNat + 16 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (16 : Word).toNat = 16 by rfl] <;> omega
  have up := a.upper
  exact ⟨ptr,ch.read a.loadBase,ch.read a.loadUsed,ch.read a.loadCap,ch.write a.writable,
    (ch.above (by omega) a.loadBase).trans a.data,
    (ch.above (by omega) a.loadUsed).trans a.len,
    (ch.above (by omega) a.loadCap).trans a.size,
    a.fits,a.positive,before,a.upper,a.room.move ch⟩

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Buffer
