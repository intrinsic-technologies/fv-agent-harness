import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ServiceHttpBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ}

def RingReads (s : X86.State σ) : Prop :=
  ∀ i : BitVec 16, DataReadable s (i.setWidth 64 + 0x10004f320) 1

omit [Separate σ] in
theorem ringLoad (p : At s 0xe75) (base : gpr s 6 = 0x10004f320) (rd : RingReads s) :
    ∃ t, CertPath s t 0xe7f ∧ Keep s t [7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope75 p.wide) 0xe78 7
    (((gpr s 1 + (gpr s 2 <<< 0) + 0).setWidth 32).setWidth 64) (pinnede75 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := ope78 p.wide) 0xe7b 7
    (((gpr a 7).setWidth 16).setWidth 64) (pinnede78 p.wide) pa.ip rfl rfl
  have b6 : gpr b 6 = 0x10004f320 := by rw [gb,ga]; exact base
  let addr := gpr b 7 + (gpr b 6 <<< 0) + 0
  have acc : DataReadable b addr 1 := by
    have eq : addr = ((gpr a 7).setWidth 16).setWidth 64 + 0x10004f320 := by
      unfold addr
      rw [b6,gb]
      simp [setReg]
    rw [eq]
    exact (rd _).of_external_eq pb.mem
  obtain ⟨t,pt,gt⟩ := pb.edit (op := ope7b p.wide) 0xe7f 7
    (mergeGPR 8 (memLoad b.external addr 8) (gpr b 7)) (pinnede7b p.wide) ⟨pb.ip,acc⟩ rfl rfl
  refine ⟨t,pt,?_⟩
  intro j free
  simp only [List.mem_singleton] at free
  rw [gt,gb,ga]
  simp only [setReg,free,ite_false]

theorem ringStore (p : At s 0xe7f) {dst : Word} {n i : Nat}
    (room : WritableRange s dst n) (lo : Launch.Machine.textEnd ≤ dst.toNat)
    (index : gpr s 2 = BitVec.ofNat 64 i) (buf : gpr s 14 = dst) (lt : i < n) :
    ∃ t, At t 0xe83 ∧ PacketStore s t 0xe83 (bump dst i) ((gpr s 7).setWidth 8) := by
  have eq : gpr s 14 + (gpr s 2 <<< 0) + 0 = bump dst i := by
    rw [index,buf]
    simp [bump]
  have w := room.bytes i lt
  exact packetStore p (op := ope7f p.wide) 0xe83 _ _ w (by rw [room.address lt]; omega)
    (pinnede7f p.wide) ⟨p.ip,by rw [← eq] at w; exact w⟩ rfl (by rw [← eq]; rfl)

omit [Separate σ] in
theorem ringContinue (p : At s 0xe83) :
    ∃ t, CertPath s t (if gpr s 3 = gpr s 2 + 1 then 0xe8b else 0xe75) ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope83 p.wide) 0xe86 2 (gpr s 2 + 1)
    (pinnede83 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,ef⟩ := pa.plain (op := ope86 p.wide) 0xe89 (pinnede86 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := ope89 p.wide) 0xe75 0xe8b 5
    (pinnede89 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (gpr a 3) (gpr a 2) := sameFlags ef.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,ga] at pt
  have site : (if !(setReg (gpr s) 2 (gpr s 2 + 1) 3 ==
      setReg (gpr s) 2 (gpr s 2 + 1) 2) then 0xe75 else 0xe8b : Nat) =
      (if gpr s 3 = gpr s 2 + 1 then 0xe8b else 0xe75) := by
    change (if !(gpr s 3 == gpr s 2 + 1) then 0xe75 else 0xe8b : Nat) = _
    simp
  rw [site] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
