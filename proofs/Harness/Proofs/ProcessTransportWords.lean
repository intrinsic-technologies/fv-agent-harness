import Harness.Proofs.ProcessTransportPairs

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

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem packetWord {m : σ} {x : Word} {a b : UInt8} {tail : Bytes}
    (h : Resident m x (a :: b :: tail)) :
    networkWord m x = (two a b).toBitVec.setWidth 32 := by
  have read (i : Nat) (lt : i < (a :: b :: tail).length) :
      memByte m (x + BitVec.ofNat 64 i) = (a :: b :: tail)[i] := by
    change (PhysicalMemory.read m (bump x i)).getD 0 = _
    rw [h i lt]; rfl
  have half : memLoad m x 16 = a.toBitVec.setWidth 16 ||| (b.toBitVec.setWidth 16 <<< 8) := by
    unfold memLoad
    rw [show List.range (16/8) = [0,1] by rfl]
    simp only [List.foldl_cons,List.foldl_nil,read 0 (by simp),read 1 (by simp)]
    have extend (y : UInt8) : BitVec.ofNat 16 y.toNat = y.toBitVec.setWidth 16 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    simp [extend]
  rw [networkWord,half]
  apply congrArg (BitVec.setWidth 32)
  change _ = (a.toBitVec.setWidth 16 <<< 8 ||| b.toBitVec.setWidth 16)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_rotateLeft,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  by_cases low : j < 8
  · simp [low,hj,show 8+j < 16 by omega]
  · have big : b.toBitVec.getLsbD j = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD,getElem?_neg b.toBitVec j low]; rfl
    simp [low,hj,show j-8 < 8 by omega,big]

theorem tcpNext (p : At s 0x687) :
    ∃ t, CertPath s t (if (gpr s 1 + (-32#64)).toNat < (gpr s 12).toNat
        then 0x678 else 0x697) ∧
      gpr t 1 = gpr s 1 + 2 ∧ Keep s t [1,6] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op687 p.wide) 0x68b 6 (gpr s 1 + 2)
    (pinned687 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op68b p.wide) 0x68f 1 (gpr a 1 + (-32#64))
    (pinned68b p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op68f p.wide) 0x692
    (pinned68f p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := CertPath.editEffect (op := op692 p.wide) pc 0x695 1 (gpr c 6)
    (pinned692 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op695 p.wide) 0x678 0x697 2
    (pinned695 p.wide) pd.ip rfl rfl
  have br : cond d 2 = decide ((gpr s 1 + (-32#64)).toNat < (gpr s 12).toNat) := by
    have same : CoreTransfer.status d = CoreTransfer.status c :=
      ed.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    have flags : CoreTransfer.status c = cmpSpec (gpr b 1) (gpr b 12) := sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_2,same,flags,Refine.cmpSpec_CF,gb,ga]; rfl
  simp only [br,decide_eq_true_eq] at pt
  refine ⟨t,pt,by rw [gt,gd,gc,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gd,gc,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

theorem ipNext (p : At s 0x51d) :
    ∃ t, CertPath s t (if (gpr s 8 + 2).toNat < 18 then 0x50e else 0x527) ∧
      gpr t 8 = gpr s 8 + 2 ∧ Keep s t [8] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op51d p.wide) 0x521 8 (gpr s 8 + 2)
    (pinned51d p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op521 p.wide) 0x525
    (pinned521 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op525 p.wide) 0x50e 0x527 2
    (pinned525 p.wide) pb.ip rfl rfl
  have br : cond b 2 = decide ((gpr s 8 + 2).toNat < 18) := by
    have flags : CoreTransfer.status b = cmpSpec (gpr a 8) (18 : Word) := sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_2,flags,Refine.cmpSpec_CF,ga]; rfl
  simp only [br,decide_eq_true_eq] at pt
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false] at free
  rw [gt,gb,ga]
  simp only [setReg,free,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
