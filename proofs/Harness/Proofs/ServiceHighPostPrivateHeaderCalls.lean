import Harness.Proofs.ServiceHighPostPrivateCalls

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

theorem overflowResult (h : At s 0x1b58)
    (r : DataReadable s (gpr s 13 + 24) 4) :
    ∃ t, ProtectedPath s t (if overflowWord s = 0 then 0x1bab else 0x1b5f) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1b58 h.wide) 0x1b5d
    (pinned1b58 h.wide) ⟨h.ip,r⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1b5d h.wide) 0x1bab 0x1b5f 4
    (pinned1b5d h.wide) pa.ip rfl rfl
  have flags : CoreTransfer.status a = cmpSpec (overflowWord s) 0 := sameFlags e.flags
  simp only [CoreTransfer.cond,condHolds_4,flags,cmpSpec_ZF,beq_iff_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

variable [StackModel σ] [Separate σ]

theorem bearerCall (h : At s 0x1b00)
    (ok : dword s 0 ≠ 0)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1b0f 0x1e8 0x1b14 ∧
      Keep s t [6, 7] ∧ gpr u 7 = Http.Cpu.descriptor s ∧ gpr u 6 = 0x1000277dd := by
  obtain ⟨z,pz,gz⟩ := Private.beginResult h
  rw [ite_eq_right ok] at pz
  obtain ⟨a,pa,ga⟩ := pz.edit (op := op1b04 h.wide) 0x1b0b 6
    (0x1000277dd) (pinned1b04 h.wide) pz.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1b0b h.wide) 0x1b0f 7
    (Http.Cpu.descriptor a) (pinned1b0b h.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga,gz]; rfl
  obtain ⟨u,call⟩ := pb.forget.call sp slot 0x1e8 0x1b14 0xffffe6d4
    (pinned1b0f h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pb.toAt (op1b0f h.wide) ⟨pb.ip,callRoom pb sp slot⟩
    (pinned1b0f h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s b [6, 7] := by
    intro j off
    simp at off
    rw [gb,ga,gz]
    simp [setReg,off]
  refine ⟨b,u,pb.safe.join (Private.call step call sp space),⟨pb.forget,sp,call⟩,keep,?_,?_⟩
  · rw [call.keep 7 (by decide)]
    simp only [Http.Cpu.descriptor,gb,ga,gz]; rfl
  · rw [call.keep 6 (by decide)]
    simp only [Http.Cpu.descriptor,gb,ga,gz]; rfl

theorem lengthCall (h : At s 0x1b28)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1b36 0x1e8 0x1b3b ∧
      Keep s t [6, 7, 13] ∧ gpr u 7 = Http.Cpu.descriptor s ∧ gpr u 6 = 0x100027212 ∧ gpr u 13 = Http.Cpu.descriptor s := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b28 h.wide) 0x1b2f 6
    (0x100027212) (pinned1b28 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1b2f h.wide) 0x1b33 13
    (Http.Cpu.descriptor a) (pinned1b2f h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1b33 h.wide) 0x1b36 7
    (gpr b 13) (pinned1b33 h.wide) pb.ip rfl rfl
  have sp : gpr c 4 = gpr s 4 := by rw [gc,gb,ga]; rfl
  obtain ⟨u,call⟩ := pc.forget.call sp slot 0x1e8 0x1b3b 0xffffe6ad
    (pinned1b36 h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pc.toAt (op1b36 h.wide) ⟨pc.ip,callRoom pc sp slot⟩
    (pinned1b36 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s c [6, 7, 13] := by
    intro j off
    simp at off
    rw [gc,gb,ga]
    simp [setReg,off]
  refine ⟨c,u,pc.safe.join (Private.call step call sp space),⟨pc.forget,sp,call⟩,keep,?_,?_,?_⟩
  · rw [call.keep 7 (by decide)]
    simp only [Http.Cpu.descriptor,gc,gb,ga]; rfl
  · rw [call.keep 6 (by decide)]
    simp only [Http.Cpu.descriptor,gc,gb,ga]; rfl
  · rw [call.keep 13 (by decide)]
    simp only [Http.Cpu.descriptor,gc,gb,ga]; rfl

theorem decimalCall (h : At s 0x1b3b)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1b44 0x204 0x1b49 ∧
      Keep s t [6, 7, 12] ∧ gpr u 7 = gpr s 13 ∧ gpr u 6 = (dword s 12).setWidth 64 ∧ gpr u 12 = (dword s 12).setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b3b h.wide) 0x1b3e 12
    ((dword s 12).setWidth 64) (pinned1b3b h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1b3e h.wide) 0x1b41 7
    (gpr a 13) (pinned1b3e h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1b41 h.wide) 0x1b44 6
    (gpr b 12) (pinned1b41 h.wide) pb.ip rfl rfl
  have sp : gpr c 4 = gpr s 4 := by rw [gc,gb,ga]; rfl
  obtain ⟨u,call⟩ := pc.forget.call sp slot 0x204 0x1b49 0xffffe6bb
    (pinned1b44 h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pc.toAt (op1b44 h.wide) ⟨pc.ip,callRoom pc sp slot⟩
    (pinned1b44 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s c [6, 7, 12] := by
    intro j off
    simp at off
    rw [gc,gb,ga]
    simp [setReg,off]
  refine ⟨c,u,pc.safe.join (Private.call step call sp space),⟨pc.forget,sp,call⟩,keep,?_,?_,?_⟩
  · rw [call.keep 7 (by decide)]
    simp only [dword,gc,gb,ga]; rfl
  · rw [call.keep 6 (by decide)]
    simp only [dword,gc,gb,ga]; rfl
  · rw [call.keep 12 (by decide)]
    simp only [dword,gc,gb,ga]; rfl

theorem separatorCall (h : At s 0x1b49)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1b53 0x1e8 0x1b58 ∧
      Keep s t [6, 7] ∧ gpr u 7 = gpr s 13 ∧ gpr u 6 = 0x10002702b := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b49 h.wide) 0x1b50 6
    (0x10002702b) (pinned1b49 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1b50 h.wide) 0x1b53 7
    (gpr a 13) (pinned1b50 h.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  obtain ⟨u,call⟩ := pb.forget.call sp slot 0x1e8 0x1b58 0xffffe690
    (pinned1b53 h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pb.toAt (op1b53 h.wide) ⟨pb.ip,callRoom pb sp slot⟩
    (pinned1b53 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s b [6, 7] := by
    intro j off
    simp at off
    rw [gb,ga]
    simp [setReg,off]
  refine ⟨b,u,pb.safe.join (Private.call step call sp space),⟨pb.forget,sp,call⟩,keep,?_,?_⟩
  · rw [call.keep 7 (by decide)]
    simp only [gb,ga]; rfl
  · rw [call.keep 6 (by decide)]
    simp only [gb,ga]; rfl

theorem headerCall (h : At s 0x1b58)
    (ro : DataReadable s (gpr s 13 + 24) 4) (ok : overflowWord s = 0)
    (rl : DataReadable s (gpr s 5 + (-0x40#64)) 8)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Called s t u 0x1bb6 0x16fd 0x1bbb ∧
      Keep s t [6, 7] ∧ gpr u 7 = stackBuf s ∧ gpr u 6 = recorded s := by
  obtain ⟨z,pz,gz⟩ := Private.overflowResult h ro
  rw [ite_eq_left ok] at pz
  have readable : DataReadable z (gpr z 5 + (-0x40#64)) 8 := by
    rw [gz]
    exact rl.of_external_eq pz.mem
  obtain ⟨a,pa,ga⟩ := pz.edit (op := op1bab h.wide) 0x1baf 6
    (recorded z) (pinned1bab h.wide) ⟨pz.ip,readable⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1baf h.wide) 0x1bb6 7
    (stackBuf a) (pinned1baf h.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga,gz]; rfl
  obtain ⟨u,call⟩ := pb.forget.call sp slot 0x16fd 0x1bbb 0xfffffb42
    (pinned1bb6 h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pb.toAt (op1bb6 h.wide) ⟨pb.ip,callRoom pb sp slot⟩
    (pinned1bb6 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  have keep : Keep s b [6, 7] := by
    intro j off
    simp at off
    rw [gb,ga,gz]
    simp [setReg,off]
  refine ⟨b,u,pb.safe.join (Private.call step call sp space),⟨pb.forget,sp,call⟩,keep,?_,?_⟩
  · rw [call.keep 7 (by decide)]
    simp only [recorded,stackBuf,pz.mem,gb,ga,gz]; rfl
  · rw [call.keep 6 (by decide)]
    simp only [recorded,stackBuf,pz.mem,gb,ga,gz]; rfl

theorem keyCallFull (h : At s 0x1b14) (read : DataReadable s (gpr s 13 + 8) 4)
    (slot : DataWritable s (pushAddr s) 8) (space : globalEnd + 64 ≤ (stackPtr s).toNat) :
    ∃ t u, ProtectedWalk s u ∧ Http.Cpu.Path s t 0x1b23 ∧ Pushed t u 0x190 (pcAt 0x1b28) ∧
      gpr u 7 = gpr s 5 + (-0x48#64) ∧ gpr u 6 = gpr s 13 + 12 ∧
      gpr u 2 = (memLoad s.external (gpr s 13 + 8) 32).setWidth 64 ∧
      gpr t 4 = gpr s 4 ∧ Keep s t [2,6,7,13] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1b14 h.wide) 0x1b18 2
    ((memLoad s.external (gpr s 13 + 8) 32).setWidth 64) (pinned1b14 h.wide)
    ⟨h.ip,read⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1b18 h.wide) 0x1b1c 13
    (gpr a 13 + 12) (pinned1b18 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1b1c h.wide) 0x1b20 7
    (gpr b 5 + (-0x48#64)) (pinned1b1c h.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op1b20 h.wide) 0x1b23 6
    (gpr c 13) (pinned1b20 h.wide) pc.ip rfl rfl
  have sp : gpr t 4 = gpr s 4 := by rw [gt,gc,gb,ga]; rfl
  obtain ⟨u,call⟩ := pt.forget.call sp slot 0x190 0x1b28 0xffffe668
    (pinned1b23 h.wide) rfl rfl (by decide)
  have step := CertStep.ofStep pt.toAt (op1b23 h.wide) ⟨pt.ip,callRoom pt sp slot⟩
    (pinned1b23 h.wide) (by decide) (by rw [call.rip]; decide) call.step
  refine ⟨t,u,pt.safe.join (Private.call step call sp space),pt.forget,call,by rw [call.keep 7 (by decide),gt,gc,gb,ga]; rfl,
    by rw [call.keep 6 (by decide),gt,gc,gb,ga]; rfl,
    by rw [call.keep 2 (by decide),gt,gc,gb,ga]; rfl,sp,?_⟩
  intro j off
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
  rw [gt,gc,gb,ga]
  simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,
    ite_eq_right off.2.2.1,ite_eq_right off.2.2.2]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
