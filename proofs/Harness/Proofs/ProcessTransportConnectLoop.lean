import Harness.Proofs.ProcessTransportConnectOps
import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceElfClockAsk

import Harness.Proofs.ServiceHttpSetup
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
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ]
    {s t u : X86.State σ} {i j n : Nat} {vs : List Word}

omit [DataModel σ] in
theorem connectTimer (p : At s 0x357) :
    ∃ t, CertPath s t 0x361 ∧
      gpr t = setReg (gpr s) 15 (gpr s 3 * 1000000 + gpr s 0) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op357 p.wide) 0x35e 15
    (BitVec.ofInt 64 ((gpr s 3).toInt * 1000000)) (pinned357 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op35e p.wide) 0x361 15
    (gpr a 15 + gpr a 0) (pinned35e p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_⟩
  rw [gt,ga,BitVec.ofInt_mul,BitVec.ofInt_toInt,
    show BitVec.ofInt 64 1000000 = 1000000 from BitVec.ofInt_ofNat 64 1000000]
  funext r
  by_cases eq : r = 15
  · subst r; simp only [setReg, ite_true, show (0 : Reg) ≠ 15 by decide, ite_false]
  simp only [setReg,eq,ite_false]

theorem connectCheck (p : At s 0x361) (rd : DataReadable s 0x10002f2c4 4) :
    let v := memLoad s.external 0x10002f2c4 32
    ∃ t, CertPath s t (if !(v == 1) then 0x3c0 else 0x36c) ∧
      gpr t = setReg (gpr s) 1 (v.setWidth 64) ∧ dword t 1 = v := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op361 p.wide) 0x367 1
    ((memLoad s.external 0x10002f2c4 32).setWidth 64) (pinned361 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op367 p.wide) 0x36a (pinned367 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op36a p.wide) 0x3c0 0x36c 5
    (pinned36a p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (dword a 1) 1 := sameFlags eb.flags
  have v : dword a 1 = memLoad s.external 0x10002f2c4 32 := by
    unfold dword
    rw [ga]
    simp [setReg]
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,v] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga),by unfold dword; rw [gt,gb]; exact v⟩

theorem synReturn (p : At s 0x392) :
    ∃ t, CertPath s t (if (dword s 0).msb then 0x3e4 else 0x396) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op392 p.wide) 0x394
    (pinned392 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op394 p.wide) 0x3e4 0x396 8
    (pinned394 p.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sf,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem synCount (p : At s 0x396) :
    ∃ t, CertPath s t (if gpr s 14 == 0 then 0x3a2 else 0x39b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op396 p.wide) 0x399
    (pinned396 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op399 p.wide) 0x3a2 0x39b 4
    (pinned399 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((gpr s 14 &&& gpr s 14) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem countRetransmit [Separate σ] (p : At s 0x39b) (w : DataWritable s 0x10002f2f0 8)
    (rmw : DataModel.Accessible .Memory_Read_Modify_Write s.external 0x10002f2f0 8) :
    ∃ t, At t 0x3a2 ∧
      PutBlock s t 0x3a2 0x10002f2f0 (memLoad s.external 0x10002f2f0 64 + 1) :=
  p.store (op := op39b p.wide) 0x3a2 0x10002f2f0 (memLoad s.external 0x10002f2f0 64 + 1)
    w (by decide) (pinned39b p.wide) ⟨p.ip,w,rmw⟩ rfl rfl

omit [DataModel σ] in
theorem synRearm (p : At s 0x3a2) :
    let next := gpr s 3 + 1000000000
    ∃ t, CertPath s t 0x3ac ∧ gpr t = setReg (setReg (gpr s) 3 next) 14 next := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op3a2 p.wide) 0x3a9 3 (gpr s 3 + 1000000000)
    (pinned3a2 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op3a9 p.wide) 0x3ac 14 (gpr a 3)
    (pinned3a9 p.wide) pa.ip rfl rfl
  exact ⟨t,pt,by rw [gt,ga]; rfl⟩

theorem connectPollReturn [StackModel σ] (p : At s 0x3b1) :
    ∃ t, CertPath s t (if (dword s 0).msb then 0x3e4 else 0x361) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := op3b1 p.wide) 0x3b3
    (pinned3b1 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op3b3 p.wide) 0x361 0x3b5 9
    (pinned3b3 p.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_9,sf,BitVec.and_self] at pb
  cases h : (dword s 0).msb with
  | false => rw [h] at pb; exact ⟨b,pb,gb.trans ga⟩
  | true =>
    rw [h] at pb
    obtain ⟨t,pt,gt,_⟩ := pb.plain (op := op3b5 p.wide) 0x3e4
      (pinned3b5 p.wide) pb.ip rfl rfl
    exact ⟨t,pt,gt.trans (gb.trans ga)⟩

theorem connectOutcome [StackModel σ] (p : At s 0x3c0) :
    ∃ t, CertPath s t 0x3e9 ∧
      gpr t = setReg (gpr s) 0 (if dword s 1 == 2 then 0 else 0xffffffff) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op3c0 p.wide) 0x3c2 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinned3c0 p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at ga
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op3c2 p.wide) 0x3c5
    (pinned3c2 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op3c5 p.wide) 0x3c8 0
    (mergeGPR 8 (if cond b 5 then 1 else 0) (gpr b 0)) (pinned3c5 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op3c8 p.wide) 0x3ca 0
    ((-dword c 0).setWidth 64) (pinned3c8 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pd.plain (op := op3ca p.wide) 0x3e9
    (pinned3ca p.wide) pd.ip rfl rfl
  have f : CoreTransfer.status b = cmpSpec (dword a 1) 2 := sameFlags eb.flags
  have copy : dword a 1 = dword s 1 := by unfold dword; rw [ga]; rfl
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,copy,gb,ga] at gc
  refine ⟨t,pt,?_⟩
  funext j
  by_cases eq : j = 0
  · subst j
    rw [gt,gd,dword,gc]
    simp only [setReg,ite_true]
    cases dword s 1 == 2 <;> decide +kernel
  · rw [gt,gd,gc]
    simp only [setReg,eq,ite_false]

theorem closeCheck (p : At s 0xba6) (rd : DataReadable s 0x10002f2c4 4) :
    let v := memLoad s.external 0x10002f2c4 32 &&& 0xfffffffe
    ∃ t, CertPath s t (if !(v == 2) then 0xc17 else 0xbb4) ∧
      gpr t = setReg (gpr s) 0 (v.setWidth 64) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opba6 p.wide) 0xbac 0
    ((memLoad s.external 0x10002f2c4 32).setWidth 64) (pinnedba6 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opbac p.wide) 0xbaf 0
    ((dword a 0 &&& 0xfffffffe).setWidth 64) (pinnedbac p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := opbaf p.wide) 0xbb2 (pinnedbaf p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := opbb2 p.wide) 0xc17 0xbb4 5
    (pinnedbb2 p.wide) pc.ip rfl rfl
  have f : CoreTransfer.status c = cmpSpec (dword b 0) 2 := sameFlags ec.flags
  have x : dword a 0 = memLoad s.external 0x10002f2c4 32 := by
    unfold dword; rw [ga]; simp [setReg]
  have y : dword b 0 = memLoad s.external 0x10002f2c4 32 &&& 0xfffffffe := by
    unfold dword; rw [gb,x]; simp [setReg]
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,y] at pt
  refine ⟨t,pt,?_⟩
  rw [gt,gc,gb,x,ga]
  funext r
  by_cases eq : r = 0
  · subst r; rfl
  simp only [setReg,eq,ite_false]

omit [DataModel σ] in
theorem closeTimer (p : At s 0xbbf) :
    ∃ t, CertPath s t 0xbc9 ∧ gpr t = setReg (gpr s) 3 (gpr s 0 + 2000000000) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opbbf p.wide) 0xbc2 3 (gpr s 0)
    (pinnedbbf p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := opbc2 p.wide) 0xbc9 3 (gpr a 3 + 2000000000)
    (pinnedbc2 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_⟩
  rw [gt,ga]
  funext r
  by_cases eq : r = 3
  · subst r; rfl
  simp only [setReg,eq,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
