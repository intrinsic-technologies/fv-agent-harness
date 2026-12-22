import Harness.Proofs.ProcessToolsWrap
import Harness.Proofs.ToolsInstall

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer.Full
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open ToolsElf (fullCode)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {origin s t : CPU}

private theorem at1030 (h : ToolsTrace.Cursor fullCode origin s 0x1030) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1033 ∧
      gpr t = gpr s ∧ cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1033
    (test_r64_r64_effect_step 0x100001030 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001030 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at1033 (h : ToolsTrace.Cursor fullCode origin s 0x1033) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 4 then 0x110b else 0x1039) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x110b else 0x1039)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001033) (jcc_rel32_effect_step 0x100001033 4 0xd2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001033) (jcc_rel32_effect_exact 0x100001033 4 0xd2) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x110b else pcAt 0x1039) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem nonempty (h : Binary.Site fullCode s 0x1030) (nz : gpr s 2 ≠ 0) :
    ∃ t, ToolsTrace.Cursor fullCode s t 0x1039 ∧ gpr t = gpr s := by
  obtain ⟨a,p,ga,f⟩ := at1030 h.tracked
  obtain ⟨t,q,gt⟩ := at1033 p
  rw [f,ite_eq_right (fun eq => nz (beq_iff_eq.mp eq))] at q
  exact ⟨t,q,gt.trans ga⟩

private theorem at1043 (h : ToolsTrace.Cursor fullCode origin s 0x1043) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1046 ∧
      gpr t = setReg (gpr s) 9 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1046
    (mov_r64_r64_effect_step 0x100001043 0x49 0xd1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001043 0x49 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 9) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl

private theorem at1046 (h : ToolsTrace.Cursor fullCode origin s 0x1046) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1049 ∧
      gpr t = setReg (gpr s) 10 (gpr s 6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1049
    (mov_r64_r64_effect_step 0x100001046 0x49 0xf2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001046 0x49 0xf2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 10) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 10,.rip]; simp; exact ne) rfl

private theorem at1049 (h : ToolsTrace.Cursor fullCode origin s 0x1049) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x104c ∧
      gpr t = setReg (gpr s) 3 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x104c
    (mov_r64_r64_effect_step 0x100001049 0x48 0xfb (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001049 0x48 0xfb (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem at104c (h : ToolsTrace.Cursor fullCode origin s 0x104c) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x104f ∧
      gpr t = setReg (gpr s) 8 ((dword s 8 ^^^ dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x104f
    (xor_r32_r32_rex_effect_step 0x10000104c 0x45 0xc0 (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x10000104c 0x45 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem at104f (h : ToolsTrace.Cursor fullCode origin s 0x104f) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1053 ∧
      gpr t = setReg (gpr s) 14 (gpr s 5 + (-32#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1053
    (lea_r64_effect_step 0x10000104f 0x4c (by decide) 6 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000104f 0x4c (by decide) 6 (.base 5 (.d8 0xe0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem at1053 (h : ToolsTrace.Cursor fullCode origin s 0x1053) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1060 ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1060
    (nop_m_effect_step 0x100001053 [0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x100001053 [0x66, 0x66, 0x66, 0x66, 0x2E] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem setupRegs (h : Binary.Site fullCode s 0x1043) :
    ∃ t, ToolsTrace.Cursor fullCode s t 0x1060 ∧
      gpr t 9 = gpr s 2 ∧ gpr t 10 = gpr s 6 ∧ gpr t 3 = gpr s 7 ∧
      gpr t 8 = 0 ∧ gpr t 14 = gpr s 5 + (-32#64) ∧
      ∀ d ∈ ([4,5,12,13,15] : List Reg), gpr t d = gpr s d := by
  obtain ⟨a,pa,ga⟩ := at1043 h.tracked
  obtain ⟨b,pb,gb⟩ := at1046 pa
  obtain ⟨c,pc,gc⟩ := at1049 pb
  obtain ⟨d,pd,gd⟩ := at104c pc
  obtain ⟨e,pe,ge⟩ := at104f pd
  obtain ⟨t,pt,gt⟩ := at1053 pe
  refine ⟨t,pt,?_⟩
  rw [gt,ge,gd,gc,gb,ga,BitVec.xor_self]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl

end JobChannel.HTTPS.Agent.ProcessTools.Installer.Full
