import Harness.Proofs.ProcessResultsStatPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1b4c)

variable {s t : CPU}

structure Prepared (s t : CPU) (pc : Nat) (src : Word) : Prop where
  path : ToolsTrace.Cursor body1b4c s t pc
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  desc : gpr t 3 = 0x10000c000
  dst : gpr t 7 = 0x10000c000
  arg : gpr t 6 = src
  off : ProcessTools.OffGate t

def modeWord (s : CPU) := memLoad s.external (gpr s 5 + (-112#64)) 32

def typeName (mode : BitVec 32) : Word :=
  if (0xf000#32 &&& mode) == 0x4000 then 0x1000032d9 else 0x10000330d

def digit (mode : BitVec 32) (shift : Nat) : Word :=
  ((mode >>> shift) &&& 7).setWidth 64

section FileType
set_option maxRecDepth 4096

private theorem maskedMode (h : Binary.Site body1b4c s 0x1b6a)
    (read : DataReadable s (gpr s 5 + (-112#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1b4c s t 0x1b72 ∧
      gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5 ∧
      dword t 0 = (0xf000#32 &&& modeWord s) := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1b6f
    (mov_r32_imm32_effect_step 0x100001b6a 0xb8 (by decide) 0xf000)
    (mov_r32_imm32_effect_exact 0x100001b6a 0xb8 (by decide) 0xf000)
    h.rip rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 0 (0xf000) := by
    refine written (t := s1) (s := s) (d := 0) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  have rd : DataReadable s1 (gpr s1 5 + (-112#64)) 4 := by
    refine DataReadable.of_external_eq ?_ p1.mem; rw [g1]; exact read
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1b72
    (and_r32_m32_effect_step_data 0x100001b6f 0 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (and_r32_m32_effect_exact_data 0x100001b6f 0 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨p1.rip,rd⟩ rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 0 ((dword s1 0 &&& memLoad s1.external (gpr s1 5 + (-112#64)) 32).setWidth 64) := by
    refine written (t := s2) (s := s1) (d := 0) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  refine ⟨s2,p2,?_,?_,?_⟩
  · rw [g2,g1]; rfl
  · rw [g2,g1]; rfl
  · have mask : dword s1 0 = 0xf000#32 := by rw [dword,g1]; rfl
    have bp : gpr s1 5 = gpr s 5 := by rw [g1]; rfl
    rw [dword,g2,mask,p1.mem,bp]
    change ((0xf000#32 &&& modeWord s).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

private theorem testDirectory {s2 : CPU} (p2 : ToolsTrace.Cursor body1b4c s s2 0x1b72) :
    ∃ t, ToolsTrace.Cursor body1b4c s t 0x1b77 ∧
      gpr t = gpr s2 ∧ cond t 4 = (dword s2 0 == 0x4000) := by
  obtain ⟨s3,p3,e3⟩ := ToolsTrace.exec p2 0x1b77
    (cmp_eax_imm32_effect_step 0x100001b72 0x4000)
    (cmp_eax_imm32_effect_exact 0x100001b72 0x4000)
    p2.rip rfl rfl rfl rfl
  have g3 : gpr s3 = gpr s2 := funext fun j => e3.agrees.agree (.reg j)
    (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have c3 : cond s3 4 = (dword s2 0 == 0x4000) := by
    have f : CoreTransfer.status s3 = cmpSpec (dword s2 0) 0x4000 := sameFlags e3.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]
  exact ⟨s3,p3,g3,c3⟩

private theorem selectName {s3 : CPU} (p3 : ToolsTrace.Cursor body1b4c s s3 0x1b77) :
    ∃ t, ToolsTrace.Cursor body1b4c s t 0x1b89 ∧
      gpr t 4 = gpr s3 4 ∧ gpr t 5 = gpr s3 5 ∧
      gpr t 6 = (if cond s3 4 then 0x1000032d9 else 0x10000330d) := by
  obtain ⟨s4,p4,e4⟩ := ToolsTrace.exec p3 0x1b7e
    (lea_r64_effect_step 0x100001b77 0x48 (by decide) 0 (.rip 0x175b) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b77 0x48 (by decide) 0 (.rip 0x175b) (by decide) (by decide) (by decide))
    p3.rip rfl rfl rfl rfl
  have g4 : gpr s4 = setReg (gpr s3) 0 (0x1000032d9) := by
    refine written (t := s4) (s := s3) (d := 0) e4.writes ?_
    intro j ne
    exact e4.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  have c4 : cond s4 4 = cond s3 4 := by
    have same : CoreTransfer.status s4 = CoreTransfer.status s3 :=
      e4.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,same]
  obtain ⟨s5,p5,e5⟩ := ToolsTrace.exec p4 0x1b85
    (lea_r64_effect_step 0x100001b7e 0x48 (by decide) 6 (.rip 0x1788) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b7e 0x48 (by decide) 6 (.rip 0x1788) (by decide) (by decide) (by decide))
    p4.rip rfl rfl rfl rfl
  have g5 : gpr s5 = setReg (gpr s4) 6 (0x10000330d) := by
    refine written (t := s5) (s := s4) (d := 6) e5.writes ?_
    intro j ne
    exact e5.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  have c5 : cond s5 4 = cond s4 4 := by
    have same : CoreTransfer.status s5 = CoreTransfer.status s4 :=
      e5.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,same]
  obtain ⟨s6,p6,e6⟩ := ToolsTrace.exec p5 0x1b89
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x100001b85 4 0x48 (by decide) 0xf0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x100001b85 4 0x48 (by decide) 0xf0 (by decide) c))
    p5.rip rfl rfl rfl rfl
  have g6 : gpr s6 = setReg (gpr s5) 6 (if cond s5 4 then gpr s5 0 else gpr s5 6) := by
    refine written (t := s6) (s := s5) (d := 6) e6.writes ?_
    intro j ne
    exact e6.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  refine ⟨s6,p6,?_,?_,?_⟩
  · rw [g6,g5,g4]; rfl
  · rw [g6,g5,g4]; rfl
  · rw [g6,c5,c4,g5,g4]; rfl

theorem args1b93 (h : Binary.Site body1b4c s 0x1b6a)
    (read : DataReadable s (gpr s 5 + (-112#64)) 4)
    : ∃ t, Prepared s t 0x1b93 (typeName (modeWord s)) := by
  obtain ⟨s2,p2,sp2,bp2,mask⟩ := maskedMode h read
  obtain ⟨s3,p3,g3,c3⟩ := testDirectory p2
  obtain ⟨s6,p6,sp6,bp6,name⟩ := selectName p3
  rw [g3] at sp6 bp6
  rw [c3,mask] at name
  obtain ⟨s7,p7,e7⟩ := ToolsTrace.exec p6 0x1b90
    (lea_r64_effect_step 0x100001b89 0x48 (by decide) 3 (.rip 0xa470) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b89 0x48 (by decide) 3 (.rip 0xa470) (by decide) (by decide) (by decide))
    p6.rip rfl rfl rfl rfl
  have g7 : gpr s7 = setReg (gpr s6) 3 (0x10000c000) := by
    refine written (t := s7) (s := s6) (d := 3) e7.writes ?_
    intro j ne
    exact e7.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl
  obtain ⟨s8,p8,e8⟩ := ToolsTrace.exec p7 0x1b93
    (mov_r64_r64_effect_step 0x100001b90 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b90 0x48 0xdf (by decide) (by decide))
    p7.rip rfl rfl rfl rfl
  have g8 : gpr s8 = setReg (gpr s7) 7 (gpr s7 3) := by
    refine written (t := s8) (s := s7) (d := 7) e8.writes ?_
    intro j ne
    exact e8.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  refine ⟨s8,p8,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p8.rip]; decide⟩
  · change gpr s8 4 = _
    rw [g8,g7]; exact sp6.trans sp2
  · rw [g8,g7]; exact bp6.trans bp2
  · rw [g8,g7]; rfl
  · rw [g8,g7]; rfl
  · rw [g8,g7]; exact name

end FileType

theorem call1b93 (h : Binary.Site body1b4c s 0x1b93)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x1190 (pcAt 0x1b98) :=
  ToolsTrace.direct h w 0x1190 0x1b98 0xfffff5f8 rfl rfl rfl rfl (by decide)

theorem args1ba2 (h : Binary.Site body1b4c s 0x1b98)
    (desc : gpr s 3 = 0x10000c000)
    : ∃ t, Prepared s t 0x1ba2 (0x100003232) := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1b9f
    (lea_r64_effect_step 0x100001b98 0x48 (by decide) 6 (.rip 0x1693) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001b98 0x48 (by decide) 6 (.rip 0x1693) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 (0x100003232) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1ba2
    (mov_r64_r64_effect_step 0x100001b9f 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001b9f 0x48 0xdf (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 7 (gpr s1 3) := by
    refine written (t := s2) (s := s1) (d := 7) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  refine ⟨s2,p2,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p2.rip]; decide⟩
  · change gpr s2 4 = _
    rw [g2,g1]; rfl
  · rw [g2,g1]; rfl
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; rfl

theorem call1ba2 (h : Binary.Site body1b4c s 0x1ba2)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x1190 (pcAt 0x1ba7) :=
  ToolsTrace.direct h w 0x1190 0x1ba7 0xfffff5e9 rfl rfl rfl rfl (by decide)

theorem args1bb8 (h : Binary.Site body1b4c s 0x1ba7)
    (desc : gpr s 3 = 0x10000c000)
    (read : DataReadable s (gpr s 5 + (-112#64)) 4)
    : ∃ t, Prepared s t 0x1bb8 (digit (modeWord s) 6) ∧ gpr t 2 = 1 := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1baa
    (mov_r32_m32_low_effect_step_data 0x100001ba7 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001ba7 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-112#64)) 32).setWidth 64) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1bad
    (shr_r32_imm8_effect_step 0x100001baa 0xee 0x6 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100001baa 0xee 0x6 (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 6 ((dword s1 6 >>> 6).setWidth 64) := by
    refine written (t := s2) (s := s1) (d := 6) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨s3,p3,e3⟩ := ToolsTrace.exec p2 0x1bb0
    (and_r32_imm8_effect_step 0x100001bad 0xe6 0x7 (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100001bad 0xe6 0x7 (by decide) (by decide))
    p2.rip rfl rfl rfl rfl
  have g3 : gpr s3 = setReg (gpr s2) 6 ((dword s2 6 &&& 7).setWidth 64) := by
    refine written (t := s3) (s := s2) (d := 6) e3.writes ?_
    intro j ne
    exact e3.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨s4,p4,e4⟩ := ToolsTrace.exec p3 0x1bb3
    (mov_r64_r64_effect_step 0x100001bb0 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bb0 0x48 0xdf (by decide) (by decide))
    p3.rip rfl rfl rfl rfl
  have g4 : gpr s4 = setReg (gpr s3) 7 (gpr s3 3) := by
    refine written (t := s4) (s := s3) (d := 7) e4.writes ?_
    intro j ne
    exact e4.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  obtain ⟨s5,p5,e5⟩ := ToolsTrace.exec p4 0x1bb8
    (mov_r32_imm32_effect_step 0x100001bb3 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001bb3 0xba (by decide) 0x1)
    p4.rip rfl rfl rfl rfl
  have g5 : gpr s5 = setReg (gpr s4) 2 (1) := by
    refine written (t := s5) (s := s4) (d := 2) e5.writes ?_
    intro j ne
    exact e5.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  refine ⟨s5,⟨p5,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p5.rip]; decide⟩,by rw [g5]; rfl⟩
  · change gpr s5 4 = _
    rw [g5,g4,g3,g2,g1]; rfl
  · rw [g5,g4,g3,g2,g1]; rfl
  · rw [g5,g4,g3,g2,g1]; exact desc
  · rw [g5,g4,g3,g2,g1]; exact desc
  · simp only [dword,g5,g4,g3,g2,g1]
    change ((((((modeWord s).setWidth 64).setWidth 32 >>> 6).setWidth 64).setWidth 32) &&& 7).setWidth 64 = _
    simp only [digit,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

theorem call1bb8 (h : Binary.Site body1b4c s 0x1bb8)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x14f0 (pcAt 0x1bbd) :=
  ToolsTrace.direct h w 0x14f0 0x1bbd 0xfffff933 rfl rfl rfl rfl (by decide)

theorem args1bce (h : Binary.Site body1b4c s 0x1bbd)
    (desc : gpr s 3 = 0x10000c000)
    (read : DataReadable s (gpr s 5 + (-112#64)) 4)
    : ∃ t, Prepared s t 0x1bce (digit (modeWord s) 3) ∧ gpr t 2 = 1 := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1bc0
    (mov_r32_m32_low_effect_step_data 0x100001bbd 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001bbd 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-112#64)) 32).setWidth 64) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1bc3
    (shr_r32_imm8_effect_step 0x100001bc0 0xee 0x3 (by decide) (by decide))
    (shr_r32_imm8_effect_exact 0x100001bc0 0xee 0x3 (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 6 ((dword s1 6 >>> 3).setWidth 64) := by
    refine written (t := s2) (s := s1) (d := 6) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨s3,p3,e3⟩ := ToolsTrace.exec p2 0x1bc6
    (and_r32_imm8_effect_step 0x100001bc3 0xe6 0x7 (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100001bc3 0xe6 0x7 (by decide) (by decide))
    p2.rip rfl rfl rfl rfl
  have g3 : gpr s3 = setReg (gpr s2) 6 ((dword s2 6 &&& 7).setWidth 64) := by
    refine written (t := s3) (s := s2) (d := 6) e3.writes ?_
    intro j ne
    exact e3.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨s4,p4,e4⟩ := ToolsTrace.exec p3 0x1bc9
    (mov_r64_r64_effect_step 0x100001bc6 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bc6 0x48 0xdf (by decide) (by decide))
    p3.rip rfl rfl rfl rfl
  have g4 : gpr s4 = setReg (gpr s3) 7 (gpr s3 3) := by
    refine written (t := s4) (s := s3) (d := 7) e4.writes ?_
    intro j ne
    exact e4.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  obtain ⟨s5,p5,e5⟩ := ToolsTrace.exec p4 0x1bce
    (mov_r32_imm32_effect_step 0x100001bc9 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001bc9 0xba (by decide) 0x1)
    p4.rip rfl rfl rfl rfl
  have g5 : gpr s5 = setReg (gpr s4) 2 (1) := by
    refine written (t := s5) (s := s4) (d := 2) e5.writes ?_
    intro j ne
    exact e5.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  refine ⟨s5,⟨p5,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p5.rip]; decide⟩,by rw [g5]; rfl⟩
  · change gpr s5 4 = _
    rw [g5,g4,g3,g2,g1]; rfl
  · rw [g5,g4,g3,g2,g1]; rfl
  · rw [g5,g4,g3,g2,g1]; exact desc
  · rw [g5,g4,g3,g2,g1]; exact desc
  · simp only [dword,g5,g4,g3,g2,g1]
    change ((((((modeWord s).setWidth 64).setWidth 32 >>> 3).setWidth 64).setWidth 32) &&& 7).setWidth 64 = _
    simp only [digit,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

theorem call1bce (h : Binary.Site body1b4c s 0x1bce)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x14f0 (pcAt 0x1bd3) :=
  ToolsTrace.direct h w 0x14f0 0x1bd3 0xfffff91d rfl rfl rfl rfl (by decide)

theorem args1be1 (h : Binary.Site body1b4c s 0x1bd3)
    (desc : gpr s 3 = 0x10000c000)
    (read : DataReadable s (gpr s 5 + (-112#64)) 4)
    : ∃ t, Prepared s t 0x1be1 (digit (modeWord s) 0) ∧ gpr t 2 = 1 := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1bd6
    (mov_r32_m32_low_effect_step_data 0x100001bd3 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001bd3 6 (.base 5 (.d8 0x90)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-112#64)) 32).setWidth 64) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1bd9
    (and_r32_imm8_effect_step 0x100001bd6 0xe6 0x7 (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100001bd6 0xe6 0x7 (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 6 ((dword s1 6 &&& 7).setWidth 64) := by
    refine written (t := s2) (s := s1) (d := 6) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨s3,p3,e3⟩ := ToolsTrace.exec p2 0x1bdc
    (mov_r64_r64_effect_step 0x100001bd9 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bd9 0x48 0xdf (by decide) (by decide))
    p2.rip rfl rfl rfl rfl
  have g3 : gpr s3 = setReg (gpr s2) 7 (gpr s2 3) := by
    refine written (t := s3) (s := s2) (d := 7) e3.writes ?_
    intro j ne
    exact e3.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  obtain ⟨s4,p4,e4⟩ := ToolsTrace.exec p3 0x1be1
    (mov_r32_imm32_effect_step 0x100001bdc 0xba (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x100001bdc 0xba (by decide) 0x1)
    p3.rip rfl rfl rfl rfl
  have g4 : gpr s4 = setReg (gpr s3) 2 (1) := by
    refine written (t := s4) (s := s3) (d := 2) e4.writes ?_
    intro j ne
    exact e4.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl
  refine ⟨s4,⟨p4,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p4.rip]; decide⟩,by rw [g4]; rfl⟩
  · change gpr s4 4 = _
    rw [g4,g3,g2,g1]; rfl
  · rw [g4,g3,g2,g1]; rfl
  · rw [g4,g3,g2,g1]; exact desc
  · rw [g4,g3,g2,g1]; exact desc
  · simp only [dword,g4,g3,g2,g1]
    change (((modeWord s).setWidth 64).setWidth 32 &&& 7).setWidth 64 = _
    simp [digit]

theorem call1be1 (h : Binary.Site body1b4c s 0x1be1)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x14f0 (pcAt 0x1be6) :=
  ToolsTrace.direct h w 0x14f0 0x1be6 0xfffff90a rfl rfl rfl rfl (by decide)

theorem args1bf0 (h : Binary.Site body1b4c s 0x1be6)
    (desc : gpr s 3 = 0x10000c000)
    : ∃ t, Prepared s t 0x1bf0 (0x1000031b5) := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1bed
    (lea_r64_effect_step 0x100001be6 0x48 (by decide) 6 (.rip 0x15c8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001be6 0x48 (by decide) 6 (.rip 0x15c8) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 (0x1000031b5) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1bf0
    (mov_r64_r64_effect_step 0x100001bed 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bed 0x48 0xdf (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 7 (gpr s1 3) := by
    refine written (t := s2) (s := s1) (d := 7) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  refine ⟨s2,p2,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p2.rip]; decide⟩
  · change gpr s2 4 = _
    rw [g2,g1]; rfl
  · rw [g2,g1]; rfl
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; rfl

theorem call1bf0 (h : Binary.Site body1b4c s 0x1bf0)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x1190 (pcAt 0x1bf5) :=
  ToolsTrace.direct h w 0x1190 0x1bf5 0xfffff59b rfl rfl rfl rfl (by decide)

theorem args1bfb (h : Binary.Site body1b4c s 0x1bf5)
    (desc : gpr s 3 = 0x10000c000)
    (read : DataReadable s (gpr s 5 + (-108#64)) 4)
    : ∃ t, Prepared s t 0x1bfb ((memLoad s.external (gpr s 5 + (-108#64)) 32).setWidth 64) := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1bf8
    (mov_r32_m32_low_effect_step_data 0x100001bf5 6 (.base 5 (.d8 0x94)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001bf5 6 (.base 5 (.d8 0x94)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 ((memLoad s.external (gpr s 5 + (-108#64)) 32).setWidth 64) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1bfb
    (mov_r64_r64_effect_step 0x100001bf8 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001bf8 0x48 0xdf (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 7 (gpr s1 3) := by
    refine written (t := s2) (s := s1) (d := 7) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  refine ⟨s2,p2,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p2.rip]; decide⟩
  · change gpr s2 4 = _
    rw [g2,g1]; rfl
  · rw [g2,g1]; rfl
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; rfl

theorem call1bfb (h : Binary.Site body1b4c s 0x1bfb)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x1270 (pcAt 0x1c00) :=
  ToolsTrace.direct h w 0x1270 0x1c00 0xfffff670 rfl rfl rfl rfl (by decide)

theorem args1c0a (h : Binary.Site body1b4c s 0x1c00)
    (desc : gpr s 3 = 0x10000c000)
    : ∃ t, Prepared s t 0x1c0a (0x10000301f) := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1c07
    (lea_r64_effect_step 0x100001c00 0x48 (by decide) 6 (.rip 0x1418) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c00 0x48 (by decide) 6 (.rip 0x1418) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 (0x10000301f) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1c0a
    (mov_r64_r64_effect_step 0x100001c07 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001c07 0x48 0xdf (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 7 (gpr s1 3) := by
    refine written (t := s2) (s := s1) (d := 7) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  refine ⟨s2,p2,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p2.rip]; decide⟩
  · change gpr s2 4 = _
    rw [g2,g1]; rfl
  · rw [g2,g1]; rfl
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; rfl

theorem call1c0a (h : Binary.Site body1b4c s 0x1c0a)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x1190 (pcAt 0x1c0f) :=
  ToolsTrace.direct h w 0x1190 0x1c0f 0xfffff581 rfl rfl rfl rfl (by decide)

theorem args1c16 (h : Binary.Site body1b4c s 0x1c0f)
    (desc : gpr s 3 = 0x10000c000)
    (read : DataReadable s (gpr s 5 + (-104#64)) 8)
    : ∃ t, Prepared s t 0x1c16 (memLoad s.external (gpr s 5 + (-104#64)) 64) := by
  obtain ⟨s1,p1,e1⟩ := ToolsTrace.exec h.tracked 0x1c13
    (mov_r64_m64_effect_step_data 0x100001c0f 0x48 (by decide) 6 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001c0f 0x48 (by decide) 6 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  have g1 : gpr s1 = setReg (gpr s) 6 (memLoad s.external (gpr s 5 + (-104#64)) 64) := by
    refine written (t := s1) (s := s) (d := 6) e1.writes ?_
    intro j ne
    exact e1.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  obtain ⟨s2,p2,e2⟩ := ToolsTrace.exec p1 0x1c16
    (mov_r64_r64_effect_step 0x100001c13 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001c13 0x48 0xdf (by decide) (by decide))
    p1.rip rfl rfl rfl rfl
  have g2 : gpr s2 = setReg (gpr s1) 7 (gpr s1 3) := by
    refine written (t := s2) (s := s1) (d := 7) e2.writes ?_
    intro j ne
    exact e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  refine ⟨s2,p2,?_,?_,?_,?_,?_,by rw [ProcessTools.OffGate,p2.rip]; decide⟩
  · change gpr s2 4 = _
    rw [g2,g1]; rfl
  · rw [g2,g1]; rfl
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; exact desc
  · rw [g2,g1]; rfl

theorem call1c16 (h : Binary.Site body1b4c s 0x1c16)
    (w : DataWritable s (pushAddr s) 8) :
    ∃ a, ToolsTrace.Pushed s a 0x1270 (pcAt 0x1c1b) :=
  ToolsTrace.direct h w 0x1270 0x1c1b 0xfffff655 rfl rfl rfl rfl (by decide)

theorem suffixPointer (h : Binary.Site body1b4c s 0x1c1b) :
    ∃ t, ToolsTrace.Cursor body1b4c s t 0x1c22 ∧ gpr t = setReg (gpr s) 6 0x100003072 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h.tracked 0x1c22
    (lea_r64_effect_step 0x100001c1b 0x48 (by decide) 6 (.rip 0x1450) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001c1b 0x48 (by decide) 6 (.rip 0x1450) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 6) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.ProcessResults.Stat
