import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportRecvOps
import Harness.Proofs.ServiceHttpSetup
import X86Proofs.Refine.Lemma.Norm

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
    [DataModel σ] {s t : X86.State σ}

def checkState (v : BitVec 32) : Nat :=
  if v = 3 then 0xed8 else if v &&& 0xfffffffb = 0 then 0xeda else 0xe2c

theorem emptyRing (p : At s 0xe12) (rd : DataReadable s 0x10002f2c4 4) :
    ∃ t, CertPath s t (checkState (memLoad s.external 0x10002f2c4 32)) ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external 0x10002f2c4 32).setWidth 64) := by
  let v := memLoad s.external 0x10002f2c4 32
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope12 p.wide) 0xe18 0
    (v.setWidth 64) (pinnede12 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := ope18 p.wide) 0xe1b (pinnede18 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := ope1b p.wide) 0xed8 0xe21 4
    (pinnede1b p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (dword a 0) 3 := sameFlags eb.flags
  have va : dword a 0 = v := by rw [dword,ga]; simp [setReg]
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,va] at pc
  by_cases fin : v = 3
  · refine ⟨c,?_,gc.trans (gb.trans ga)⟩
    rw [checkState,ite_eq_left fin]
    simpa [fin] using pc
  have start : CertPath s c 0xe21 := by
    rw [ite_eq_right (mt beq_iff_eq.mp fin)] at pc
    exact pc
  obtain ⟨d,pd,gd,ed⟩ := start.plain (op := ope21 p.wide) 0xe26 (pinnede21 p.wide)
    start.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := ope26 p.wide) 0xeda 0xe2c 4
    (pinnede26 p.wide) pd.ip rfl rfl
  have z : (CoreTransfer.status d).ZF = ((dword c 0 &&& 0xfffffffb) == 0) := ed.flags.2.2.2.1
  have vc : dword c 0 = v := by rw [dword,gc,gb]; exact va
  rw [CoreTransfer.cond,condHolds_4,z,vc] at pt
  refine ⟨t,?_,gt.trans (gd.trans (gc.trans (gb.trans ga)))⟩
  rw [checkState,ite_eq_right fin]
  by_cases bad : v &&& 0xfffffffb = 0
  · rw [ite_eq_left (beq_iff_eq.mpr bad)] at pt
    rw [ite_eq_left bad]
    exact pt
  · rw [ite_eq_right (mt beq_iff_eq.mp bad)] at pt
    rw [ite_eq_right bad]
    exact pt

omit [DataModel σ] in
theorem eof (p : At s 0xed8) :
    ∃ t, CertPath s t 0xeda ∧ gpr t = setReg (gpr s) 3 0 := by
  obtain ⟨t,pt,gt⟩ := (CertPath.start p).edit (op := oped8 p.wide) 0xeda 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinneded8 p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at gt
  exact ⟨t,pt,gt⟩

theorem afterPoll (p : At s 0xe31) :
    ∃ t, CertPath s t (if (dword s 0).msb then 0xeda else 0xe39) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (CertPath.start p).plain (op := ope31 p.wide) 0xe33
    (pinnede31 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := ope33 p.wide) 0xeda 0xe39 8
    (pinnede33 p.wide) pa.ip rfl rfl
  have sign : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb :=
    e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sign,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem afterClock (p : At s 0xe3e) :
    ∃ t, CertPath s t (if (gpr s 0).toNat < (gpr s 12).toNat then 0xe06 else 0xe43) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (CertPath.start p).plain (op := ope3e p.wide) 0xe41
    (pinnede3e p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := ope41 p.wide) 0xe06 0xe43 2
    (pinnede41 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 12) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,by simpa using pt,gt.trans ga⟩

theorem expired [StackModel σ] [Separate σ] (p : At s 0xe43) (w : DataWritable s 0x10002e000 8) :
    ∃ t, CertWalk s t ∧ At t 0xeda ∧ Binary.Change s t 0x10002e000 0x10002e008 ∧
      memLoad t.external 0x10002e000 64 = 0x1000273d1 ∧ gpr t = setReg (gpr s) 0 0x1000273d1 := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := ope43 p.wide) 0xe4a 0 0x1000273d1
    (pinnede43 p.wide) p.ip rfl rfl
  have first : Binary.Change s a 0x10002e000 0x10002e008 := .still pa.mem
  have wa := first.write w
  obtain ⟨b,pb,st⟩ := packetStore pa.toAt (op := ope4a p.wide) 0xe51 0x10002e000 (gpr a 0)
    wa (by decide) (pinnede4a p.wide) ⟨pa.ip,wa⟩ rfl rfl
  obtain ⟨t,pt,gt,_⟩ := (CertPath.start pb).plain (op := ope51 p.wide) 0xeda
    (pinnede51 p.wide) pb.ip rfl rfl
  refine ⟨t,pa.walk.join ((CertWalk.one st.cert).join pt.walk),pt.toAt,
    (first.then st.change).then (.still pt.mem),?_,gt.trans (st.regs.trans ga)⟩
  rw [pt.mem,readBack st.toPutBlock (by decide) (by decide),ga]
  rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
