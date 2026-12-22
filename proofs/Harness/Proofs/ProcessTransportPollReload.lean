import Harness.Proofs.ProcessTransportPollSpill
import Harness.Proofs.ProcessTransportPollAckCall

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {i n : Nat} {vs : List Word}
    {cfg : FilterConfig} {z : Socket}

def SavedPacket (s : X86.State σ) :=
  Payload (memLoad s.external (stackPtr s+8) 64) (gpr s 13) (gpr s 15)

theorem SavedPacket.after {a b c : Word} (p : SavedPacket s)
    (h : AfterAck s n (a::b::c::vs) cfg z t) : SavedPacket t := by
  have off : (stackPtr s).toNat ≤ (stackPtr s+8).toNat := by
    have lim : (stackPtr t).toNat + 8 ≤ memoryLimit σ := h.frame.bank.used.1.low
    rw [h.sp] at lim
    have room : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have fit : (stackPtr s+8).toNat + 8 ≤ 2^64 := by
    rw [← h.sp]
    exact Nat.le_trans h.frame.bank.used.2.2.1.low MemoryLayout.limit_le
  unfold SavedPacket
  rw [h.sp,loadAcross (x := stackPtr s+8) (bits := 64) h.writes.change fit (.inr off),
    h.saved 13 (by decide),h.saved 15 (by decide)]
  exact p

theorem Here.reload (h : Here root s 0x9e9 n vs) (access : GlobalAccess s) (pkt : SavedPacket s) :
    ∃ t, CertPath s t 0x9f4 ∧ Keep s t [0,10,11] ∧
      Payload (gpr t 10) (gpr t 13) (gpr t 15) := by
  obtain ⟨x,y,z,f⟩ := h.frame
  have p : At s 0x9e9 := ⟨f.mapped,f.ready,f.wide,f.rip⟩
  obtain ⟨sv,sq,sf⟩ := h.scratch
  have flags : DataReadable s (gpr s 5 + 0xffffffffffffffd4) 4 := by
    rw [sf]
    exact (access.part (i := 4) (k := 4) h.pairSlot (by decide)).1
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op9e9 p.wide) 0x9ec 0 _
    (pinned9e9 p.wide) ⟨p.ip,flags⟩ rfl rfl
  have seq : DataReadable a (gpr a 5 + 0xffffffffffffffd0) 4 := by
    have eq : gpr a 5 = gpr s 5 := by rw [ga]; rfl
    rw [eq,sq]
    have r := (access.part (i := 0) (k := 4) h.pairSlot (by decide)).1
    rw [show bump (stackPtr s+8+8) 0 = stackPtr s+8+8 from BitVec.add_zero _] at r
    exact r.of_external_eq pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op9ec p.wide) 0x9f0 11 _
    (pinned9ec p.wide) ⟨pa.ip,seq⟩ rfl rfl
  have ptr : gpr b 5 + 0xffffffffffffffc8 = stackPtr s + 8 := by
    rw [gb,ga]; exact sv
  have rd : DataReadable b (gpr b 5 + 0xffffffffffffffc8) 8 := by
    rw [ptr]
    exact f.bank.used.2.2.1.of_external_eq pb.mem
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op9f0 p.wide) 0x9f4 10
    (memLoad b.external (gpr b 5 + 0xffffffffffffffc8) 64)
    (pinned9f0 p.wide) ⟨pb.ip,rd⟩ rfl rfl
  have kt : Keep s t [0,10,11] := by
    intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]
  refine ⟨t,pt,kt,?_⟩
  rw [kt 13 (by decide),kt 15 (by decide),gt,ptr,pb.mem]
  exact pkt

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
