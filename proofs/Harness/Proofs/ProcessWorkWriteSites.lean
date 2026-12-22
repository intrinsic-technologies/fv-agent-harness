import Harness.Proofs.ToolsEffectsOps
import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.ToolsSharedExecution

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body18a0)
variable {s t origin : CPU}

def writeCode : Region := ⟨0x1904,(body18a0.bytes.drop 0x64).take 0x52⟩

private theorem inWrite {i : Nat} (h : Binary.Site body18a0 s i) :
    Binary.Site writeCode s i :=
  ⟨h.ready,h.rip,h.wide,Wrapper.slice (p := pcAt body18a0.base) (bytes := body18a0.bytes)
    h.text 0x64 writeCode.bytes rfl⟩

private theorem at1904 (h : ToolsTrace.Cursor writeCode origin s 0x1904) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x190b ∧
      gpr t = setReg (gpr s) 7 (0x100030210) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x190b
    (lea_r64_effect_step 0x100001904 0x48 (by decide) 7 (.rip 0x2e905) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001904 0x48 (by decide) 7 (.rip 0x2e905) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem call190b (h : Binary.Site writeCode s 0x190b)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0xf70 (pcAt 0x1910) :=
  ToolsTrace.direct h room 0xf70 0x1910 0xfffff660 rfl rfl rfl rfl (by decide)

private theorem at1910 (h : ToolsTrace.Cursor writeCode origin s 0x1910) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1913 ∧
      gpr t = setReg (gpr s) 8 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1913
    (mov_r64_r64_effect_step 0x100001910 0x49 0xc0 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001910 0x49 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem at1913 (h : ToolsTrace.Cursor writeCode origin s 0x1913) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x191a ∧
      gpr t = setReg (gpr s) 7 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x191a
    (lea_r64_effect_step 0x100001913 0x48 (by decide) 7 (.rip 0x2a7b6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001913 0x48 (by decide) 7 (.rip 0x2a7b6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at191a (h : ToolsTrace.Cursor writeCode origin s 0x191a) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x191f ∧
      gpr t = setReg (gpr s) 6 (0x241) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x191f
    (mov_r32_imm32_effect_step 0x10000191a 0xbe (by decide) 0x241)
    (mov_r32_imm32_effect_exact 0x10000191a 0xbe (by decide) 0x241)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at191f (h : ToolsTrace.Cursor writeCode origin s 0x191f) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1924 ∧
      gpr t = setReg (gpr s) 2 (0x1a4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1924
    (mov_r32_imm32_effect_step 0x10000191f 0xba (by decide) 0x1a4)
    (mov_r32_imm32_effect_exact 0x10000191f 0xba (by decide) 0x1a4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1924 (h : ToolsTrace.Cursor writeCode origin s 0x1924) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1929 ∧
      gpr t = setReg (gpr s) 0 (0x4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1929
    (mov_r32_imm32_effect_step 0x100001924 0xb8 (by decide) 0x4)
    (mov_r32_imm32_effect_exact 0x100001924 0xb8 (by decide) 0x4)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at192b (h : ToolsTrace.Cursor writeCode origin s 0x192b) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x192e ∧
      gpr t = setReg (gpr s) 3 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x192e
    (mov_r64_r64_effect_step 0x10000192b 0x48 0xc3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000192b 0x48 0xc3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl

private theorem at192e (h : ToolsTrace.Cursor writeCode origin s 0x192e) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1931 ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1931
    (test_r64_r64_effect_step 0x10000192e 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000192e 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at1931 (h : ToolsTrace.Cursor writeCode origin s 0x1931) :
    ∃ t, ToolsTrace.Cursor writeCode origin t (if cond s 8 then 0x1f31 else 0x1937) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1f31 else 0x1937)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001931) (jcc_rel32_effect_step 0x100001931 8 0x5fa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001931) (jcc_rel32_effect_exact 0x100001931 8 0x5fa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1f31 else pcAt 0x1937) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1937 (h : ToolsTrace.Cursor writeCode origin s 0x1937) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x193e ∧
      gpr t = setReg (gpr s) 6 (0x100030210) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x193e
    (lea_r64_effect_step 0x100001937 0x48 (by decide) 6 (.rip 0x2e8d2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001937 0x48 (by decide) 6 (.rip 0x2e8d2) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at193e (h : ToolsTrace.Cursor writeCode origin s 0x193e) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1941 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1941
    (mov_r64_r64_effect_step 0x10000193e 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000193e 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1941 (h : ToolsTrace.Cursor writeCode origin s 0x1941) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1944 ∧
      gpr t = setReg (gpr s) 2 (gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1944
    (mov_r64_r64_effect_step 0x100001941 0x4c 0xc2 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001941 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem call1944 (h : Binary.Site writeCode s 0x1944)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1030 (pcAt 0x1949) :=
  ToolsTrace.direct h room 0x1030 0x1949 0xfffff6e7 rfl rfl rfl rfl (by decide)

private theorem at1949 (h : ToolsTrace.Cursor writeCode origin s 0x1949) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x194c ∧
      gpr t = setReg (gpr s) 14 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x194c
    (mov_r64_r64_effect_step 0x100001949 0x49 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001949 0x49 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem at194c (h : ToolsTrace.Cursor writeCode origin s 0x194c) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1951 ∧
      gpr t = setReg (gpr s) 0 (0x5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1951
    (mov_r32_imm32_effect_step 0x10000194c 0xb8 (by decide) 0x5)
    (mov_r32_imm32_effect_exact 0x10000194c 0xb8 (by decide) 0x5)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1951 (h : ToolsTrace.Cursor writeCode origin s 0x1951) :
    ∃ t, ToolsTrace.Cursor writeCode origin t 0x1954 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1954
    (mov_r64_r64_effect_step 0x100001951 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001951 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem spReg (u : CPU) : stackPtr u = gpr u 4 := rfl

theorem lengthArg (h : Binary.Site body18a0 s 0x1904) :
    ∃ t, ToolsTrace.Cursor writeCode s t 0x190b ∧ gpr t 7 = 0x100030210 ∧
      stackPtr t = stackPtr s := by
  obtain ⟨t,path,reg⟩ := at1904 (inWrite h).tracked
  refine ⟨t,path,?_⟩
  simp only [spReg,reg,setReg]
  exact ⟨rfl,rfl⟩

theorem openArgs (h : Binary.Site body18a0 s 0x1910) :
    ∃ t, ToolsTrace.Cursor writeCode s t 0x1929 ∧ gpr t 0 = 4 ∧
      gpr t 7 = 0x10002c0d0 ∧ gpr t 6 = 0x241 ∧ gpr t 2 = 420 ∧
      gpr t 8 = gpr s 0 ∧ stackPtr t = stackPtr s := by
  obtain ⟨a,pa,ea⟩ := at1910 (inWrite h).tracked
  obtain ⟨b,pb,eb⟩ := at1913 pa
  obtain ⟨c,pc,ec⟩ := at191a pb
  obtain ⟨d,pd,ed⟩ := at191f pc
  obtain ⟨t,pt,et⟩ := at1924 pd
  refine ⟨t,pt,?_⟩
  simp only [spReg,et,ed,ec,eb,ea,setReg]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem writeArgs (h : Binary.Site body18a0 s 0x192b) (fd : gpr s 0 = 2) :
    ∃ t, ToolsTrace.Cursor writeCode s t 0x1944 ∧ gpr t 7 = 2 ∧
      gpr t 6 = 0x100030210 ∧ gpr t 2 = gpr s 8 ∧ gpr t 3 = 2 ∧
      stackPtr t = stackPtr s := by
  obtain ⟨a,pa,ea⟩ := at192b (inWrite h).tracked
  obtain ⟨b,pb,eb,neg⟩ := at192e pa
  obtain ⟨c,pc,ec⟩ := at1931 pb
  have pos : cond b 8 = false := by rw [neg,ea]; change (gpr s 0).msb = false; rw [fd]; rfl
  rw [pos] at pc
  obtain ⟨d,pd,ed⟩ := at1937 pc
  obtain ⟨e,pe,ee⟩ := at193e pd
  obtain ⟨t,pt,et⟩ := at1941 pe
  refine ⟨t,pt,?_⟩
  simp only [spReg,et,ee,ed,ec,eb,ea,setReg]
  exact ⟨fd,rfl,rfl,fd,rfl⟩

theorem closeArgs (h : Binary.Site body18a0 s 0x1949) (fd : gpr s 3 = 2) :
    ∃ t, ToolsTrace.Cursor writeCode s t 0x1954 ∧ gpr t 0 = 5 ∧
      gpr t 7 = 2 ∧ gpr t 14 = gpr s 0 ∧ stackPtr t = stackPtr s := by
  obtain ⟨a,pa,ea⟩ := at1949 (inWrite h).tracked
  obtain ⟨b,pb,eb⟩ := at194c pa
  obtain ⟨t,pt,et⟩ := at1951 pb
  refine ⟨t,pt,?_⟩
  simp only [spReg,et,eb,ea,setReg]
  exact ⟨rfl,fd,rfl,rfl⟩

end JobChannel.HTTPS.Agent.ProcessWorkWrite
