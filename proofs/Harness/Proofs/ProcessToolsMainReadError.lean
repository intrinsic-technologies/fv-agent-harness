import Harness.Proofs.ProcessToolsMainReadAdvance

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t origin : CPU} {body : Bool}

private theorem errorTest (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xbc 0x14d)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xbf 0x150) ∧
      gpr t = gpr s ∧ cond t 5 = !(gpr s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xbf 0x150)
    (test_r64_r64_effect_step (pcAt (readPC body 0xbc 0x14d)) 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact (pcAt (readPC body 0xbc 0x14d)) 0x48 0xc0 (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have flag : (CoreTransfer.status t).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,flag,BitVec.and_self]

private theorem errorFlag (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xbf 0x150)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xc2 0x153) ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xc2 0x153)
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step (pcAt (readPC body 0xbf 0x150)) 5 0xc0 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact (pcAt (readPC body 0xbf 0x150)) 5 0xc0 (by decide) (by decide) c))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)⟩

private theorem prefixTest (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xc2 0x153)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xc5 0x156) ∧
      gpr t = gpr s ∧ cond t 5 = !(dword s 8 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xc5 0x156)
    (test_r32_r32_rex_effect_step (pcAt (readPC body 0xc2 0x153)) 0x45 0xc0 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact (pcAt (readPC body 0xc2 0x153)) 0x45 0xc0 (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have flag : (CoreTransfer.status t).ZF = ((dword s 8 &&& dword s 8) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,flag,BitVec.and_self]

private theorem prefixFlag (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xc5 0x156)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xc8 0x159) ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (if cond s 5 then 1 else 0) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xc8 0x159)
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_effect_step (pcAt (readPC body 0xc5 0x156)) 5 0xc2 (by decide) (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_effect_exact (pcAt (readPC body 0xc5 0x156)) 5 0xc2 (by decide) (by decide) c))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)⟩

private theorem mergeFlags (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xc8 0x159)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xca 0x15b) ∧
      gpr t = setReg (gpr s) 2 (mergeGPR 8 (octet s 2 ||| octet s 0) (gpr s 2)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xca 0x15b)
    (or_r8_r8_effect_step (pcAt (readPC body 0xc8 0x159)) 0xc2 (by decide) (by decide) (by decide))
    (or_r8_r8_effect_exact (pcAt (readPC body 0xc8 0x159)) 0xc2 (by decide) (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem widenFlag (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xca 0x15b)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xce 0x15f) ∧
      gpr t = setReg (gpr s) 9 (((octet s 2).setWidth 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xce 0x15f)
    (movzx_r32_r8_rex_effect_step (pcAt (readPC body 0xca 0x15b)) 0x44 (by decide) 0xca (by decide))
    (movzx_r32_r8_rex_effect_exact (pcAt (readPC body 0xca 0x15b)) 0x44 (by decide) 0xca (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)⟩

private theorem negateFlag (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xce 0x15f)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xd1 0x162) ∧
      gpr t = setReg (gpr s) 9 ((-dword s 9).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xd1 0x162)
    (neg_r32_rex_effect_step (pcAt (readPC body 0xce 0x15f)) 0x41 0xd9 (by decide) (by decide) (by decide))
    (neg_r32_rex_effect_exact (pcAt (readPC body 0xce 0x15f)) 0x41 0xd9 (by decide) (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,written (t := t) (s := s) (d := 9) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem retryTest (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xd1 0x162)) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xd3 0x164) ∧
      gpr t = gpr s ∧ cond t 5 = !(octet s 1 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xd3 0x164)
    (test_r8_r8_effect_step (pcAt (readPC body 0xd1 0x162)) 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact (pcAt (readPC body 0xd1 0x162)) 0xc9 (by decide) (by decide) (by decide))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by cases body <;> rfl)
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have flag : (CoreTransfer.status t).ZF = ((octet s 1 &&& octet s 1) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,flag,BitVec.and_self]

private theorem noRetry (h : ToolsTrace.Cursor (readCode body) origin s (readPC body 0xd3 0x164))
    (nz : cond s 5 = false) :
    ∃ t, ToolsTrace.Cursor (readCode body) origin t (readPC body 0xd5 0x166) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (readPC body 0xd5 0x166)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = (pcAt (readPC body 0xd3 0x164))) (jcc_rel8_effect_step (pcAt (readPC body 0xd3 0x164)) 5 (if body then 0xb1 else 0xa2)) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by cases body <;> decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = (pcAt (readPC body 0xd3 0x164))) (jcc_rel8_effect_exact (pcAt (readPC body 0xd3 0x164)) 5 (if body then 0xb1 else 0xa2)) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by cases body <;> decide) h.wide)⟩))
    h.rip (by cases body <;> rfl) (by cases body <;> rfl) rfl (by
      cases body
      · change (if cond s 5 then pcAt 0x77 else pcAt 0xd5) = _
        exact ite_eq_right (Bool.eq_false_iff.mp nz)
      · change (if cond s 5 then pcAt 0x117 else pcAt 0x166) = _
        exact ite_eq_right (Bool.eq_false_iff.mp nz))
    (by cases body <;> decide)
    (by unfold ToolsTrace.EncodingAt; cases body <;> kernel_rfl)
    (by unfold ToolsTrace.Flows ToolsTrace.Enough; cases body <;> kernel_rfl)
    (by intro q _; exact ToolsTrace.noOperand q (by cases body <;> kernel_rfl))
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem errorWord (x y : Bool) :
    let v : BitVec 8 := (if x then 1 else 0) ||| (if y then 1 else 0)
    (-(v.setWidth 32)) = 0 ∨ (-(v.setWidth 32)) = -1 := by
  cases x <;> cases y <;> decide

theorem readError (site : Binary.Site (readCode body) s (readPC body 0xaa 0x13b))
    (bad : (gpr s 0).toInt ≤ 0) :
    ∃ t, ToolsTrace.Cursor (readCode body) s t (readPC body 0xd5 0x166) ∧
      (dword t 9 = 0 ∨ dword t 9 = -1) ∧ stackPtr t = stackPtr s ∧ gpr t 14 = gpr s 14 := by
  obtain ⟨u,p,cl,keep⟩ := stopRead site bad
  obtain ⟨a,pa,ga,_⟩ := errorTest p
  obtain ⟨b,pb,gb⟩ := errorFlag pa
  obtain ⟨c,pc,gc,_⟩ := prefixTest pb
  obtain ⟨d,pd,gd⟩ := prefixFlag pc
  obtain ⟨e,pe,ge⟩ := mergeFlags pd
  obtain ⟨f,pf,gf⟩ := widenFlag pe
  obtain ⟨g,pg,gg⟩ := negateFlag pf
  obtain ⟨x,px,gx,z⟩ := retryTest pg
  have clear : octet g 1 = 0 := by
    rw [octet,gg,gf,ge,gd,gc,gb,ga]
    exact cl
  rw [clear] at z
  obtain ⟨t,pt,gt⟩ := noRetry px z
  have al : octet d 0 = (if cond a 5 then 1 else 0) := by
    rw [octet,gd,gc,gb]
    exact setWidth_mergeGPR8 _ _
  have dl : octet d 2 = (if cond c 5 then 1 else 0) := by
    rw [octet,gd]
    exact setWidth_mergeGPR8 _ _
  have combined : octet e 2 = (octet d 2 ||| octet d 0) := by
    rw [octet,ge]
    exact setWidth_mergeGPR8 _ _
  have wide : dword f 9 = (octet e 2).setWidth 32 := by
    rw [dword,gf]
    exact ToolsArgs.narrow32 _
  have value : dword t 9 = -(octet e 2).setWidth 32 := by
    rw [dword,gt,gx,gg,wide]
    exact ToolsArgs.narrow32 _
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [value,combined,dl,al]
    exact errorWord _ _
  · change gpr t 4 = gpr s 4
    rw [gt,gx,gg,gf,ge,gd,gc,gb,ga]
    exact keep 4 (by decide)
  · rw [gt,gx,gg,gf,ge,gd,gc,gb,ga]
    exact keep 14 (by decide)

end JobChannel.HTTPS.Agent.ProcessTools.Main
