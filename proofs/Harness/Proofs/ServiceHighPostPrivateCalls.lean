import Harness.Proofs.ServiceHighPostPrivateStep
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ServiceHttpTurn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http Http.Cpu ServiceElf.Ops
open Secure (globalEnd Point)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body : Bytes} {ra : Word}

theorem startResult (h : At s 0x1af5) :
    ∃ t, ProtectedPath s t (if dword s 0 = 0 then 0x1b5f else 0x1afb) ∧
        gpr t = setReg (gpr s) 3 0 := by
  obtain ⟨z,pz,gz⟩ := (ProtectedPath.start h).edit (op := op1af5 h.wide) 0x1af7 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinned1af5 h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at gz
  obtain ⟨a,pa,ga,e⟩ := pz.plain (op := op1af7 h.wide) 0x1af9
    (pinned1af7 h.wide) pz.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1af9 h.wide) 0x1b5f 0x1afb 4
    (pinned1af9 h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword z 0 &&& dword z 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  have zero : dword z 0 = dword s 0 := by rw [dword,gz]; rfl
  rw [zero] at pt
  exact ⟨t,pt,by rw [gt,ga,gz]; rfl⟩

theorem beginResult (h : At s 0x1b00) :
    ∃ t, ProtectedPath s t (if dword s 0 = 0 then 0x1b5f else 0x1b04) ∧
        gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1b00 h.wide) 0x1b02
    (pinned1b00 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1b02 h.wide) 0x1b5f 0x1b04 4
    (pinned1b02 h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem headerResult (h : At s 0x1bbb) :
    ∃ t, ProtectedPath s t (if dword s 0 = 0 then 0x1b5f else 0x1bbf) ∧
        gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1bbb h.wide) 0x1bbd
    (pinned1bbb h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1bbd h.wide) 0x1b5f 0x1bbf 4
    (pinned1bbd h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem bodyResult (h : At s 0x1bca) :
    ∃ t, ProtectedPath s t (if dword s 0 = 0 then 0x1b5f else 0x1bce) ∧
        gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1bca h.wide) 0x1bcc
    (pinned1bca h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1bcc h.wide) 0x1b5f 0x1bce 4
    (pinned1bcc h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem callRoom {i : Nat} {a : X86.State σ} (p : ProtectedPath s a i)
    (sp : gpr a 4 = gpr s 4) (slot : DataWritable s (pushAddr s) 8) :
    DataWritable a (pushAddr a) 8 := by
  rw [show pushAddr a = pushAddr s from congrArg (fun x : Word => x - 8) sp]
  exact slot.of_external_eq p.mem

variable [StackModel σ]

theorem beginCall [Separate σ] (h : At s 0x1af5)
    (ok : dword s 0 ≠ 0)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1afb 0x12d6 0x1b00 ∧
      Keep s t [3] ∧ gpr u 3 = 0 := by
  obtain ⟨z,pz,gz⟩ := Private.startResult h
  rw [ite_eq_right ok] at pz
  have sp : gpr z 4 = gpr s 4 := by rw [gz]; rfl
  obtain ⟨u,call⟩ := pz.forget.call sp slot 0x12d6 0x1b00 0xfffff7d6
    (pinned1afb h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pz.toAt (op1afb h.wide) ⟨pz.ip,callRoom pz sp slot⟩
    (pinned1afb h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s z [3] := by
    intro j off
    simp at off
    rw [gz]
    simp [setReg,off]
  refine ⟨z,u,pz.safe.join (Private.call step call sp space),⟨pz.forget,sp,call⟩,keep,?_⟩
  · rw [call.keep 3 (by decide)]
    simp only [gz]; rfl

theorem bodyCall [Separate σ] (h : At s 0x1bbb)
    (ok : dword s 0 ≠ 0)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1bc5 0x16fd 0x1bca ∧
      Keep s t [6, 7] ∧ gpr u 7 = gpr s 15 ∧ gpr u 6 = gpr s 12 := by
  obtain ⟨z,pz,gz⟩ := Private.headerResult h
  rw [ite_eq_right ok] at pz
  obtain ⟨a,pa,ga⟩ := pz.edit (op := op1bbf h.wide) 0x1bc2 7
    (gpr z 15) (pinned1bbf h.wide) pz.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1bc2 h.wide) 0x1bc5 6
    (gpr a 12) (pinned1bc2 h.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga,gz]; rfl
  obtain ⟨u,call⟩ := pb.forget.call sp slot 0x16fd 0x1bca 0xfffffb33
    (pinned1bc5 h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pb.toAt (op1bc5 h.wide) ⟨pb.ip,callRoom pb sp slot⟩
    (pinned1bc5 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s b [6, 7] := by
    intro j off
    simp at off
    rw [gb,ga,gz]
    simp [setReg,off]
  refine ⟨b,u,pb.safe.join (Private.call step call sp space),⟨pb.forget,sp,call⟩,keep,?_,?_⟩
  · rw [call.keep 7 (by decide)]
    simp only [gb,ga,gz]; rfl
  · rw [call.keep 6 (by decide)]
    simp only [gb,ga,gz]; rfl

theorem responseCall [Separate σ] (h : At s 0x1bca)
    (ok : dword s 0 ≠ 0)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1bd1 0x1bda 0x1bd6 ∧
      Keep s t [7] ∧ gpr u 7 = gpr s 14 := by
  obtain ⟨z,pz,gz⟩ := Private.bodyResult h
  rw [ite_eq_right ok] at pz
  obtain ⟨a,pa,ga⟩ := pz.edit (op := op1bce h.wide) 0x1bd1 7
    (gpr z 14) (pinned1bce h.wide) pz.ip rfl rfl
  have sp : gpr a 4 = gpr s 4 := by rw [ga,gz]; rfl
  obtain ⟨u,call⟩ := pa.forget.call sp slot 0x1bda 0x1bd6 0x4
    (pinned1bd1 h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pa.toAt (op1bd1 h.wide) ⟨pa.ip,callRoom pa sp slot⟩
    (pinned1bd1 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s a [7] := by
    intro j off
    simp at off
    rw [ga,gz]
    simp [setReg,off]
  refine ⟨a,u,pa.safe.join (Private.call step call sp space),⟨pa.forget,sp,call⟩,keep,?_⟩
  · rw [call.keep 7 (by decide)]
    simp only [ga,gz]; rfl

omit [StackModel σ] in
theorem failed {i : Nat} (q : PostFrame root s ra i)
    (site : i = 0x1af5 ∨ i = 0x1b00 ∨ i = 0x1bbb ∨ i = 0x1bca)
    (no : dword s 0 = 0) (zero : i ≠ 0x1af5 → gpr s 3 = 0) :
    ∃ t, ProtectedPath s t 0x1b5f ∧ PostFrame root t ra 0x1b5f ∧ dword t 3 = 0 := by
  have h := savedAt q.point.toFrame
  rcases site with rfl | sites
  · obtain ⟨t,path,g⟩ := Private.startResult h
    rw [ite_eq_left no] at path
    exact ⟨t,path,q.read path.forget (by change gpr t 4 = _; rw [g]; rfl)
      (by rw [g]; rfl),by rw [dword,g]; rfl⟩
  have z := zero (by rcases sites with rfl | rfl | rfl <;> decide)
  have reach : ∃ t, ProtectedPath s t 0x1b5f ∧ gpr t = gpr s := by
    rcases sites with rfl | rfl | rfl
    · simpa only [ite_eq_left no] using Private.beginResult h
    · simpa only [ite_eq_left no] using Private.headerResult h
    · simpa only [ite_eq_left no] using Private.bodyResult h
  obtain ⟨t,path,g⟩ := reach
  exact ⟨t,path,q.read path.forget (congrFun g 4) (congrFun g 5),by rw [dword,g,z]; rfl⟩

theorem parsed (q : PostFrame root s ra 0x1bd6) :
    ∃ t, ProtectedPath s t 0x1b5f ∧ PostFrame root t ra 0x1b5f ∧ dword t 3 = dword s 0 := by
  have h := savedAt q.point.toFrame
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1bd6 h.wide) 0x1bd8 3
    ((dword s 0).setWidth 64) (pinned1bd6 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := op1bd8 h.wide) 0x1b5f
    (pinned1bd8 h.wide) pa.ip rfl rfl
  refine ⟨t,pt,q.read pt.forget (by change gpr t 4 = _; rw [gt,ga]; rfl)
    (by rw [gt,ga]; rfl),?_⟩
  rw [dword,gt,ga]
  change ((dword s 0).setWidth 64).setWidth 32 = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
