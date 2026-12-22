import Harness.Proofs.ProcessScrubPhysical
import Harness.Proofs.ProcessScrubSyscallTable
import Harness.Proofs.Service.ElfBytes

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine
open X86.Machine (PhysicalMemory)
open X86Proofs (mem_codeRange)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

private theorem lowWord (m : SlotMem) (x : Word) (op : memLoad m x 16 = 0x050f) :
    (memByte m (bump x 0)).toNat = 15 ∧ (memByte m (bump x 1)).toNat = 5 := by
  let a := (memByte m (bump x 0)).toNat
  let b := (memByte m (bump x 1)).toNat
  have al : a < 256 := UInt8.toNat_lt _
  have bl : b < 256 := UInt8.toNat_lt _
  change (0#16 ||| (BitVec.ofNat 16 a <<< (0 : Nat))) |||
    (BitVec.ofNat 16 b <<< (8 : Nat)) = 0x050f at op
  rw [BitVec.shiftLeft_zero,BitVec.zero_or] at op
  have val := congrArg BitVec.toNat op
  have fits : b <<< 8 < 2^16 := by rw [Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^16 by omega),Nat.mod_eq_of_lt (show b < 2^16 by omega),
    Nat.mod_eq_of_lt fits,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (i := 8) al,
    Nat.shiftLeft_eq] at val
  change b * 2^8 + a = 1295 at val
  change a = 15 ∧ b = 5
  omega

theorem serviceQuiet : ServiceQuiet := by
  intro r j s u boundary step source call
  obtain ⟨op,ip,pin,_,code,bound,size,positive,_⟩ := step.checked
  have low : op.off < 0x4c6e := by
    rw [ip] at source
    change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 op.off).toNat < 0x100004c6e at source
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat] at source
    omega
  have read (d : Nat) (lt : d < op.raw.length) :
      memByte (slotCpu r j).external (bump (slotCpu r j).RIP d) =
        atOffset (0x1000+(op.off+d)) := by
    have actual := pin.2 ⟨d,lt⟩
    rw [ServiceElf.byte,ServiceElf.origin] at actual
    have stored : PhysicalMemory.read s.external (bump (JobChannel.Startup.pcAt op.off) d) = some op.raw[d] :=
      (code _ (mem_codeRange _ op.raw d lt)).2
    unfold memByte
    rw [boundary.projection.rip,ip,boundary.projection.bytes]
    exact (congrArg (fun b : Option UInt8 => b.getD 0) stored).trans actual.symm
  obtain ⟨first,second⟩ := lowWord (slotCpu r j).external (slotCpu r j).RIP call.2.1
  rw [read 0 positive] at first
  rcases syscallBytes op.off low first with zero | ⟨two,ne⟩
  · exact (Nat.ne_of_gt positive) (size.symm.trans zero)
  · rw [size] at two
    rw [read 1 two] at second
    exact ne second

theorem certQuiet : CertQuiet :=
  fun boundary step => serviceQuiet boundary step.service (certLow step)

end Harness.Proofs.ProcessScrub
