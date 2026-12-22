import Harness.Proofs.ServiceElfBufferLoop
import Harness.Proofs.ServiceHttpSetup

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
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t u root : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word} {xs : Bytes} {vs : List Word}

omit [StackModel σ] [Separate σ] in
theorem Space.ranges (a : Space s d base used cap xs) :
    (used+base).toNat = used.toNat + base.toNat ∧
    (d+8).toNat = d.toNat + 8 ∧
    (stackPtr s).toNat + 8 ≤ (used+base).toNat ∧
    (used+base).toNat + xs.length ≤ (d+8).toNat ∧
    (stackPtr s).toNat ≤ d.toNat := by
  have lo := a.lower
  have hi := a.upper
  have room := a.fits
  have small := a.loadBase.low
  have limit : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
  have ub := BitVec.toNat_add_of_lt (x := used) (y := base) (by omega)
  have off : (d+8).toNat = d.toNat + 8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  omega

omit [StackModel σ] [Separate σ] in
theorem Input.move (r : Input s base used xs)
    (ch : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat) :
    Binary.ByteSource t (gpr s 6) xs := by
  have hi := r.ahead
  have small := (used+base).isLt
  refine ⟨fun i lt => ch.read (r.source.read i lt),?_⟩
  intro i lt
  rw [ch.other _ _,r.source.data i lt]
  have apart := r.apart
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

end JobChannel.HTTPS.Agent.ServiceElf.Buffer
