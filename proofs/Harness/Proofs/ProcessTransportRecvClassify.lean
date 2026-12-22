import Harness.Proofs.ProcessTransportRecvDeliver
import Harness.Proofs.ProcessTransportRecvIdle

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {n : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}

theorem classify (frame : Fr s 0xe06 n vs) (m : GlobalAccess s) :
    ∃ t, CertWalk s t ∧ t.external = s.external ∧ Keep s t [0,3] ∧
      ((Fr t 0xe56 n vs ∧ gpr t 0 = memLoad t.external Global.rcv_len 64 ∧ gpr t 0 ≠ 0) ∨
        (Fr t 0xe2c n vs ∧ gpr t 3 = gpr s 3 ∧ memLoad t.external Global.state 32 ≠ 4) ∨
        (Fr t 0xeda n vs ∧ (gpr t 3 = 0 ∨ gpr t 3 = gpr s 3))) := by
  have h : Http.Cpu.At s 0xe06 := ⟨frame.mapped,frame.ready,frame.wide,frame.rip⟩
  obtain ⟨a,pa,ga⟩ := dispatch h (m.read (by decide))
  have cast {t : X86.State σ} {j : Nat} (p : CertPath s t j) (k : Keep s t [0,3]) :
      Fr t j n vs :=
    ⟨p.mapped,frame.wide,p.ready,p.ip,frame.bank.same (k 4 (by decide)) p.mem⟩
  split at pa
  · obtain ⟨b,pb,gb⟩ := emptyRing pa.toAt ((m.same pa.mem).read (by decide))
    have k : Keep s b [0,3] := by
      intro r free
      have ne : r ≠ 0 := fun e => free (by simp [e])
      rw [gb,ga,setReg,ite_eq_right ne,setReg,ite_eq_right ne]
    have bx : gpr b 3 = gpr s 3 := by rw [gb,ga]; rfl
    unfold checkState at pb
    split at pb
    · obtain ⟨t,pt,gt⟩ := eof pb.toAt
      have keep : Keep s t [0,3] := by
        intro r free
        have ne : r ≠ 3 := fun e => free (by simp [e])
        rw [gt,setReg,ite_eq_right ne,k _ free]
      have path := pa.join (pb.join pt)
      exact ⟨t,path.walk,path.mem,keep,.inr (.inr ⟨cast path keep,.inl (by rw [gt]; rfl)⟩)⟩
    split at pb
    · have path := pa.join pb
      exact ⟨b,path.walk,path.mem,k,.inr (.inr ⟨cast path k,.inr bx⟩)⟩
    · rename_i alive
      have path := pa.join pb
      refine ⟨b,path.walk,path.mem,k,.inr (.inl ⟨cast path k,bx,?_⟩)⟩
      intro dead
      rw [pb.mem,Global.state] at dead
      rw [dead] at alive
      exact alive (by decide)
  · rename_i nonempty
    have k : Keep s a [0,3] := by
      intro r free
      have ne : r ≠ 0 := fun e => free (by simp [e])
      rw [ga,setReg,ite_eq_right ne]
    exact ⟨a,pa.walk,pa.mem,k,.inl ⟨cast pa k,by rw [ga,pa.mem]; rfl,by rw [ga]; exact nonempty⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
