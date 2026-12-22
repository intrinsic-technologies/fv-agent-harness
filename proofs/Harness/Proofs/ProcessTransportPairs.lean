import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ProcessTransportSendOps
import Harness.Proofs.ServiceSecureTimeCheck
import Harness.Proofs.SpecSupport.Network.TCP.Sum
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

def networkWord (m : σ) (a : Word) : BitVec 32 :=
  ((memLoad m a 16).rotateLeft 8).setWidth 32

omit [Bindings] in
private theorem extendSwap (w : BitVec 16) :
    let x := w.setWidth 64
    let y := mergeGPR 16 ((x.setWidth 16).rotateLeft 8) x
    ((y.setWidth 16).setWidth 64).setWidth 32 = (w.rotateLeft 8).setWidth 32 := by
  dsimp only
  rw [Refine.setWidth_mergeGPR _ _ (Nat.le_refl _) (by decide),BitVec.setWidth_eq]
  simp

def tcpPtr (s : X86.State σ) := gpr s 1 + (gpr s 15 <<< 0) + (-1#64)

theorem tcpPair (p : At s 0x678) (rd : DataReadable s (tcpPtr s) 2) :
    ∃ t, CertPath s t 0x687 ∧
      dword t 0 = dword s 0 + networkWord s.external (tcpPtr s) ∧
      Keep s t [0,6] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op678 p.wide) 0x67e 6
    ((memLoad s.external (tcpPtr s) 16).setWidth 64) (pinned678 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op67e p.wide) 0x682 6
    (mergeGPR 16 (((gpr a 6).setWidth 16).rotateLeft 8) (gpr a 6))
    (pinned67e p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op682 p.wide) 0x685 6
    (((gpr b 6).setWidth 16).setWidth 64) (pinned682 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op685 p.wide) 0x687 0
    ((dword c 0 + dword c 6).setWidth 64) (pinned685 p.wide) pc.ip rfl rfl
  have same : dword c 0 = dword s 0 := by unfold dword; rw [gc,gb,ga]; rfl
  have word : dword c 6 = networkWord s.external (tcpPtr s) := by
    unfold dword
    rw [gc,gb,ga]
    exact extendSwap _
  refine ⟨t,pt,?_,?_⟩
  · unfold dword
    rw [gt]
    change ((dword c 0 + dword c 6).setWidth 64).setWidth 32 = _
    rw [same,word]
    simp [dword]
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2,ite_false]

def ipPtr (s : X86.State σ) := gpr s 8 + (gpr s 15 <<< 0) + 16

theorem ipPair (p : At s 0x50e) (rd : DataReadable s (ipPtr s) 2) :
    ∃ t, CertPath s t 0x51d ∧
      dword t 7 = dword s 7 + networkWord s.external (ipPtr s) ∧
      Keep s t [7,1] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op50e p.wide) 0x514 1
    ((memLoad s.external (ipPtr s) 16).setWidth 64) (pinned50e p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op514 p.wide) 0x518 1
    (mergeGPR 16 (((gpr a 1).setWidth 16).rotateLeft 8) (gpr a 1))
    (pinned514 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op518 p.wide) 0x51b 1
    (((gpr b 1).setWidth 16).setWidth 64) (pinned518 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op51b p.wide) 0x51d 7
    ((dword c 7 + dword c 1).setWidth 64) (pinned51b p.wide) pc.ip rfl rfl
  have same : dword c 7 = dword s 7 := by unfold dword; rw [gc,gb,ga]; rfl
  have word : dword c 1 = networkWord s.external (ipPtr s) := by
    unfold dword
    rw [gc,gb,ga]
    exact extendSwap _
  refine ⟨t,pt,?_,?_⟩
  · unfold dword
    rw [gt]
    change ((dword c 7 + dword c 1).setWidth 64).setWidth 32 = _
    rw [same,word]
    simp [dword]
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
