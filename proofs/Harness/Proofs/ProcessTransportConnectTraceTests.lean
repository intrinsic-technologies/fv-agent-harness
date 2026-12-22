import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ServiceStepsWindow
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessTransportConnectFailure
import Harness.Proofs.ProcessTransportConnectClosing

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {s : Slot.CPU}

theorem protectedSynDeadline (p : At s 0x371) :
    ∃ t, ProtectedPath s t (if !decide ((gpr s 0).toNat < (gpr s 15).toNat) then 0x3cc else 0x376) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := op371 p.wide) 0x374
    (pinned371 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op374 p.wide) 0x3cc 0x376 3
    (pinned374 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 15) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedResendCheck (p : At s 0x379) :
    ∃ t, ProtectedPath s t (if decide ((gpr s 0).toNat < (gpr s 14).toNat) then 0x3ac else 0x37e) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := op379 p.wide) 0x37c
    (pinned379 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op37c p.wide) 0x3ac 0x37e 2
    (pinned37c p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 14) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedCloseDeadline (p : At s 0xbdc) :
    ∃ t, ProtectedPath s t (if !decide ((gpr s 0).toNat < (gpr s 3).toNat) then 0xbea else 0xbe1) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := opbdc p.wide) 0xbdf
    (pinnedbdc p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbdf p.wide) 0xbea 0xbe1 3
    (pinnedbdf p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (gpr s 0) (gpr s 3) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedCloseDead (p : At s 0xbea) (rd : DataReadable s 0x10002f2c4 4) :
    ∃ t, ProtectedPath s t (if (memLoad s.external 0x10002f2c4 32 == 4) then 0xc11 else 0xbf3) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := opbea p.wide) 0xbf1
    (pinnedbea p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbf1 p.wide) 0xc11 0xbf3 4
    (pinnedbf1 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external 0x10002f2c4 32) (4) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedCloseBuffer (p : At s 0xbf3) (rd : DataReadable s 0x10002f2a0 8) :
    ∃ t, ProtectedPath s t (if !(memLoad s.external 0x10002f2a0 64 == 0) then 0xc11 else 0xbfd) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := opbf3 p.wide) 0xbfb
    (pinnedbf3 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbfb p.wide) 0xc11 0xbfd 5
    (pinnedbfb p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external 0x10002f2a0 64) (0) := sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedSynDispatch (p : At s 0x376) :
    ∃ t, ProtectedPath s t
      (if (gpr s 0).toNat < (gpr s 14).toNat then 0x3ac else 0x37e) ∧
      gpr t = setReg (gpr s) 3 (gpr s 0) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op376 p.wide) 0x379 3 (gpr s 0)
    (pinned376 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := protectedResendCheck pa.toAt
  simp only [ga,decide_eq_true_eq] at pt
  exact ⟨t,pa.join pt,gt.trans ga⟩

theorem protectedCloseRepeat (p : At s 0xbe6) :
    ∃ t, ProtectedPath s t (if dword s 0 == 0 then 0xbc9 else 0xbea) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := opbe6 p.wide) 0xbe8
    (pinnedbe6 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opbe8 p.wide) 0xbc9 0xbea 4
    (pinnedbe8 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedCloseDrained (p : At s 0xbc9)
    (una : DataReadable s 0x10002f2c0 4) (nxt : DataReadable s 0x10002f2bc 4) :
    let x := memLoad s.external 0x10002f2c0 32
    let y := memLoad s.external 0x10002f2bc 32
    ∃ t, ProtectedPath s t (if x == y then 0xbea else 0xbd7) ∧
      gpr t = setReg (gpr s) 0 (x.setWidth 64) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := opbc9 p.wide) 0xbcf 0
    ((memLoad s.external 0x10002f2c0 32).setWidth 64)
    (pinnedbc9 p.wide) ⟨p.ip,una⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := opbcf p.wide) 0xbd5
    (pinnedbcf p.wide) ⟨pa.ip,nxt.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := opbd5 p.wide) 0xbea 0xbd7 4
    (pinnedbd5 p.wide) pb.ip rfl rfl
  have f : CoreTransfer.status b =
      cmpSpec (dword a 0) (memLoad a.external 0x10002f2bc 32) := sameFlags eb.flags
  have x : dword a 0 = memLoad s.external 0x10002f2c0 32 := by
    unfold dword
    rw [ga]
    simp [setReg]
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,x,pa.mem] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

theorem protectedConnectTimer (p : At s 0x357) :
    ∃ t, ProtectedPath s t 0x361 ∧
      gpr t = setReg (gpr s) 15 (gpr s 3 * 1000000 + gpr s 0) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op357 p.wide) 0x35e 15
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

theorem protectedConnectCheck (p : At s 0x361) (rd : DataReadable s 0x10002f2c4 4) :
    let v := memLoad s.external 0x10002f2c4 32
    ∃ t, ProtectedPath s t (if !(v == 1) then 0x3c0 else 0x36c) ∧
      gpr t = setReg (gpr s) 1 (v.setWidth 64) ∧ dword t 1 = v := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op361 p.wide) 0x367 1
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

theorem protectedSynReturn (p : At s 0x392) :
    ∃ t, ProtectedPath s t (if (dword s 0).msb then 0x3e4 else 0x396) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := op392 p.wide) 0x394
    (pinned392 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op394 p.wide) 0x3e4 0x396 8
    (pinned394 p.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sf,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedSynCount (p : At s 0x396) :
    ∃ t, ProtectedPath s t (if gpr s 14 == 0 then 0x3a2 else 0x39b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := op396 p.wide) 0x399
    (pinned396 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op399 p.wide) 0x3a2 0x39b 4
    (pinned399 p.wide) pa.ip rfl rfl
  have z : (CoreTransfer.status a).ZF = ((gpr s 14 &&& gpr s 14) == 0) := ea.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem protectedSynRearm (p : At s 0x3a2) :
    let next := gpr s 3 + 1000000000
    ∃ t, ProtectedPath s t 0x3ac ∧ gpr t = setReg (setReg (gpr s) 3 next) 14 next := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op3a2 p.wide) 0x3a9 3 (gpr s 3 + 1000000000)
    (pinned3a2 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op3a9 p.wide) 0x3ac 14 (gpr a 3)
    (pinned3a9 p.wide) pa.ip rfl rfl
  exact ⟨t,pt,by rw [gt,ga]; rfl⟩

theorem protectedConnectPollReturn (p : At s 0x3b1) :
    ∃ t, ProtectedPath s t (if (dword s 0).msb then 0x3e4 else 0x361) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p).plain (op := op3b1 p.wide) 0x3b3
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

theorem protectedConnectOutcome (p : At s 0x3c0) :
    ∃ t, ProtectedPath s t 0x3e9 ∧
      gpr t = setReg (gpr s) 0 (if dword s 1 == 2 then 0 else 0xffffffff) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op3c0 p.wide) 0x3c2 0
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

theorem protectedCloseCheck (p : At s 0xba6) (rd : DataReadable s 0x10002f2c4 4) :
    let v := memLoad s.external 0x10002f2c4 32 &&& 0xfffffffe
    ∃ t, ProtectedPath s t (if !(v == 2) then 0xc17 else 0xbb4) ∧
      gpr t = setReg (gpr s) 0 (v.setWidth 64) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := opba6 p.wide) 0xbac 0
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

theorem protectedCloseTimer (p : At s 0xbbf) :
    ∃ t, ProtectedPath s t 0xbc9 ∧ gpr t = setReg (gpr s) 3 (gpr s 0 + 2000000000) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := opbbf p.wide) 0xbc2 3 (gpr s 0)
    (pinnedbbf p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := opbc2 p.wide) 0xbc9 3 (gpr a 3 + 2000000000)
    (pinnedbc2 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_⟩
  rw [gt,ga]
  funext r
  by_cases eq : r = 3
  · subst r; rfl
  simp only [setReg,eq,ite_false]

theorem protectedFailedCode (p : At s 0x3e4) :
    ∃ t, ProtectedPath s t 0x3e9 ∧ gpr t = setReg (gpr s) 0 0xffffffff :=
  (ProtectedPath.start p).edit (op := op3e4 p.wide) 0x3e9 0 0xffffffff (pinned3e4 p.wide) p.ip rfl rfl

theorem protectedErrorAddress (timeout : Bool) (p : At s (if timeout then 0x3cc else 0x3b7)) :
    ∃ t, ProtectedPath s t 0x3d3 ∧
      gpr t = setReg (gpr s) 0 (if timeout then 0x10002761c else 0x1000271dc) := by
  cases timeout with
  | true =>
    exact (ProtectedPath.start p).edit (op := op3cc p.wide) 0x3d3 0 0x10002761c (pinned3cc p.wide) p.ip rfl rfl
  | false =>
    obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op3b7 p.wide) 0x3be 0 0x1000271dc
      (pinned3b7 p.wide) p.ip rfl rfl
    obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op3be p.wide) 0x3d3
      (pinned3be p.wide) pa.ip rfl rfl
    exact ⟨t,pt,gt.trans ga⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
