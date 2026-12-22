import Harness.Proofs.ToolsStringPath
import Harness.Proofs.Service.ElfBytes
import Harness.Proofs.Broker.Context

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Ulib
open ToolsArgs (Returned LibLayout LibMemory libSpill CStringAt WriteLayout CopyInput
  writePrefix CompareResult octetEq countNonzero readFirst)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

def memcpyCode : Region := ⟨0x1f, [0x55,0x48,0x89,0xe5,0x48,0x89,0xf8,0x48,0x85,0xd2,0x74,0x12,0x31,0xc9,0x40,0x8a,0x3c,0xe,0x40,0x88,0x3c,0x8,0x48,0xff,0xc1,0x48,0x39,0xca,0x75,0xf0,0x5d,0xc3]⟩
omit [Bindings] in
theorem memcpyFound : memcpyCode.found image := sectionAt (by decide +kernel)

def memsetCode : Region := ⟨0x82, [0x55,0x48,0x89,0xe5,0x48,0x89,0xf8,0x48,0x85,0xd2,0x74,0xe,0x31,0xc9,0x40,0x88,0x34,0x8,0x48,0xff,0xc1,0x48,0x39,0xca,0x75,0xf4,0x5d,0xc3]⟩
omit [Bindings] in
theorem memsetFound : memsetCode.found image := sectionAt (by decide +kernel)

def memcmpCode : Region := ⟨0x9e, [0x55,0x48,0x89,0xe5,0x48,0x85,0xd2,0x74,0x18,0x31,0xc9,0xf,0xb6,0x4,0xf,0x44,0xf,0xb6,0x4,0xe,0x44,0x38,0xc0,0x75,0xc,0x48,0xff,0xc1,0x48,0x39,0xca,0x75,0xea,0x31,0xc0,0xeb,0x3,0x44,0x29,0xc0,0x5d,0xc3]⟩
omit [Bindings] in
theorem memcmpFound : memcmpCode.found image := sectionAt (by decide +kernel)

def strlenCode : Region := ⟨0xc8, [0x55,0x48,0x89,0xe5,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0x80,0x7c,0x7,0x1,0x0,0x48,0x8d,0x40,0x1,0x75,0xf5,0x5d,0xc3]⟩
omit [Bindings] in
theorem strlenFound : strlenCode.found image := sectionAt (by decide +kernel)

def strcmpCode : Region := ⟨0xe0, [0x55,0x48,0x89,0xe5,0x8a,0x7,0x84,0xc0,0x74,0x1a,0x48,0xff,0xc7,0x3a,0x6,0x75,0xe,0x48,0xff,0xc6,0x8a,0x7,0x48,0xff,0xc7,0x84,0xc0,0x75,0xf0,0x31,0xc0,0xf,0xb6,0xc0,0xeb,0x2,0x31,0xc0,0xf,0xb6,0xe,0x29,0xc8,0x5d,0xc3]⟩
omit [Bindings] in
theorem strcmpFound : strcmpCode.found image := sectionAt (by decide +kernel)

def strncmpCode : Region := ⟨0x10d, [0x55,0x48,0x89,0xe5,0x48,0x85,0xd2,0x74,0x1b,0x31,0xc9,0xf,0xb6,0x4,0xf,0x44,0x8a,0x4,0xe,0x85,0xc0,0x74,0x11,0x44,0x38,0xc0,0x75,0xc,0x48,0xff,0xc1,0x48,0x39,0xca,0x75,0xe7,0x31,0xc0,0xeb,0x6,0x41,0xf,0xb6,0xc8,0x29,0xc8,0x5d,0xc3]⟩
omit [Bindings] in
theorem strncmpFound : strncmpCode.found image := sectionAt (by decide +kernel)

def strchrCode : Region := ⟨0x13d, [0x48,0x89,0xf8,0x40,0xf,0xbe,0xce,0xf,0xbe,0x17,0x39,0xd1,0x74,0x18,0x55,0x48,0x89,0xe5,0x84,0xd2,0x74,0xd,0xf,0xbe,0x50,0x1,0x48,0xff,0xc0,0x39,0xd1,0x75,0xf1,0xeb,0x2,0x31,0xc0,0x5d,0xc3]⟩
omit [Bindings] in
theorem strchrFound : strchrCode.found image := sectionAt (by decide +kernel)

private theorem x20 (h : Cursor memcpyCode origin s 0x20) :
    ∃ t, Cursor memcpyCode origin t 0x23 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x23
    (mov_r64_r64_effect_step 0x100000020 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000020 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem x23 (h : Cursor memcpyCode origin s 0x23) :
    ∃ t, Cursor memcpyCode origin t 0x26 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := exec h 0x26
    (mov_r64_r64_effect_step 0x100000023 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000023 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x26 (h : Cursor memcpyCode origin s 0x26) :
    ∃ t, Cursor memcpyCode origin t 0x29 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x29
    (test_r64_r64_effect_step 0x100000026 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000026 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x29 [DataModel σ] (h : Cursor memcpyCode origin s 0x29) :
    ∃ t, Cursor memcpyCode origin t (if cond s 4 then 0x3d else 0x2b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x3d else 0x2b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000029) (jcc_rel8_effect_step 0x100000029 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000029) (jcc_rel8_effect_exact 0x100000029 4 0x12) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x3d else pcAt 0x2b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x2b (h : Cursor memcpyCode origin s 0x2b) :
    ∃ t, Cursor memcpyCode origin t 0x2d ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x2d
    (xor_r32_r32_effect_step 0x10000002b 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000002b 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x2d [DataModel σ] (h : Cursor memcpyCode origin s 0x2d) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, Cursor memcpyCode origin t 0x31 ∧
      gpr t = setReg (gpr s) 7 (mergeGPR 8 (memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8) (gpr s 7)) := by
  obtain ⟨t,go,e⟩ := exec h 0x31
    (mov_r8_m8_rex_effect_step_data 0x10000002d 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x10000002d 0x40 (by decide) 7 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem x31 [DataModel σ] (h : Binary.Site memcpyCode s 0x31)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0x35 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 7) := by
  refine putBlock (n := 8) h 0x35 w (octet s 7)
    (mov_m8_r8_rex_effect_step_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000031 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem x35 (h : Cursor memcpyCode origin s 0x35) :
    ∃ t, Cursor memcpyCode origin t 0x38 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x38
    (inc_r64_effect_step 0x100000035 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000035 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x38 (h : Cursor memcpyCode origin s 0x38) :
    ∃ t, Cursor memcpyCode origin t 0x3b ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x3b
    (cmp_r64_r64_effect_step 0x100000038 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000038 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x3b [DataModel σ] (h : Cursor memcpyCode origin s 0x3b) :
    ∃ t, Cursor memcpyCode origin t (if cond s 5 then 0x2d else 0x3d) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x2d else 0x3d)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000003b) (jcc_rel8_effect_step 0x10000003b 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000003b) (jcc_rel8_effect_exact 0x10000003b 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x2d else pcAt 0x3d) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x83 (h : Cursor memsetCode origin s 0x83) :
    ∃ t, Cursor memsetCode origin t 0x86 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0x86
    (mov_r64_r64_effect_step 0x100000083 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000083 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem x86 (h : Cursor memsetCode origin s 0x86) :
    ∃ t, Cursor memsetCode origin t 0x89 ∧
      gpr t = setReg (gpr s) 0 (gpr s 7) := by
  obtain ⟨t,go,e⟩ := exec h 0x89
    (mov_r64_r64_effect_step 0x100000086 0x48 0xf8 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100000086 0x48 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x89 (h : Cursor memsetCode origin s 0x89) :
    ∃ t, Cursor memsetCode origin t 0x8c ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0x8c
    (test_r64_r64_effect_step 0x100000089 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100000089 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem x8c [DataModel σ] (h : Cursor memsetCode origin s 0x8c) :
    ∃ t, Cursor memsetCode origin t (if cond s 4 then 0x9c else 0x8e) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0x9c else 0x8e)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000008c) (jcc_rel8_effect_step 0x10000008c 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000008c) (jcc_rel8_effect_exact 0x10000008c 4 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x9c else pcAt 0x8e) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x8e (h : Cursor memsetCode origin s 0x8e) :
    ∃ t, Cursor memsetCode origin t 0x90 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0x90
    (xor_r32_r32_effect_step 0x10000008e 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x10000008e 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x90 [DataModel σ] (h : Binary.Site memsetCode s 0x90)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutBlock s t 0x94 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 6) := by
  refine putBlock (n := 8) h 0x94 w (octet s 6)
    (mov_m8_r8_rex_effect_step_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100000090 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem x94 (h : Cursor memsetCode origin s 0x94) :
    ∃ t, Cursor memsetCode origin t 0x97 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x97
    (inc_r64_effect_step 0x100000094 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100000094 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x97 (h : Cursor memsetCode origin s 0x97) :
    ∃ t, Cursor memsetCode origin t 0x9a ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := exec h 0x9a
    (cmp_r64_r64_effect_step 0x100000097 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100000097 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x9a [DataModel σ] (h : Cursor memsetCode origin s 0x9a) :
    ∃ t, Cursor memsetCode origin t (if cond s 5 then 0x90 else 0x9c) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0x90 else 0x9c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000009a) (jcc_rel8_effect_step 0x10000009a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000009a) (jcc_rel8_effect_exact 0x10000009a 5 0xf4) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x90 else pcAt 0x9c) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x9f (h : Cursor memcmpCode origin s 0x9f) :
    ∃ t, Cursor memcmpCode origin t 0xa2 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0xa2
    (mov_r64_r64_effect_step 0x10000009f 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000009f 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xa2 (h : Cursor memcmpCode origin s 0xa2) :
    ∃ t, Cursor memcmpCode origin t 0xa5 ∧
      gpr t = gpr s ∧
      cond t 4 = (gpr s 2 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0xa5
    (test_r64_r64_effect_step 0x1000000a2 0x48 0xd2 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x1000000a2 0x48 0xd2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((gpr s 2 &&& gpr s 2) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xa5 [DataModel σ] (h : Cursor memcmpCode origin s 0xa5) :
    ∃ t, Cursor memcmpCode origin t (if cond s 4 then 0xbf else 0xa7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 4 then 0xbf else 0xa7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000a5) (jcc_rel8_effect_step 0x1000000a5 4 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000a5) (jcc_rel8_effect_exact 0x1000000a5 4 0x18) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0xbf else pcAt 0xa7) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xa7 (h : Cursor memcmpCode origin s 0xa7) :
    ∃ t, Cursor memcmpCode origin t 0xa9 ∧
      gpr t = setReg (gpr s) 1 ((dword s 1 ^^^ dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xa9
    (xor_r32_r32_effect_step 0x1000000a7 0xc9 (by decide))
    (xor_r32_r32_effect_exact 0x1000000a7 0xc9 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xa9 [DataModel σ] (h : Cursor memcmpCode origin s 0xa9) (rd : DataReadable s (gpr s 7 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, Cursor memcmpCode origin t 0xad ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 7 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xad
    (movzx_r32_m8_effect_step_data 0x1000000a9 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x1000000a9 0 (.sib 7 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xad [DataModel σ] (h : Cursor memcmpCode origin s 0xad) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, Cursor memcmpCode origin t 0xb2 ∧
      gpr t = setReg (gpr s) 8 ((memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xb2
    (movzx_r32_m8_rex_effect_step_data 0x1000000ad 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000000ad 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xb2 (h : Cursor memcmpCode origin s 0xb2) :
    ∃ t, Cursor memcmpCode origin t 0xb5 ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == octet s 8) := by
  obtain ⟨t,go,e⟩ := exec h 0xb5
    (cmp_r8_r8_rex_effect_step 0x1000000b2 0x44 0xc0 (by decide) (by decide))
    (cmp_r8_r8_rex_effect_exact 0x1000000b2 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) (octet s 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xb5 [DataModel σ] (h : Cursor memcmpCode origin s 0xb5) :
    ∃ t, Cursor memcmpCode origin t (if cond s 5 then 0xc3 else 0xb7) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0xc3 else 0xb7)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000b5) (jcc_rel8_effect_step 0x1000000b5 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000b5) (jcc_rel8_effect_exact 0x1000000b5 5 0xc) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xc3 else pcAt 0xb7) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xb7 (h : Cursor memcmpCode origin s 0xb7) :
    ∃ t, Cursor memcmpCode origin t 0xba ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := exec h 0xba
    (inc_r64_effect_step 0x1000000b7 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000b7 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem xba (h : Cursor memcmpCode origin s 0xba) :
    ∃ t, Cursor memcmpCode origin t 0xbd ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := exec h 0xbd
    (cmp_r64_r64_effect_step 0x1000000ba 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000000ba 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xbd [DataModel σ] (h : Cursor memcmpCode origin s 0xbd) :
    ∃ t, Cursor memcmpCode origin t (if cond s 5 then 0xa9 else 0xbf) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0xa9 else 0xbf)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000bd) (jcc_rel8_effect_step 0x1000000bd 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000bd) (jcc_rel8_effect_exact 0x1000000bd 5 0xea) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xa9 else pcAt 0xbf) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xbf (h : Cursor memcmpCode origin s 0xbf) :
    ∃ t, Cursor memcmpCode origin t 0xc1 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xc1
    (xor_r32_r32_effect_step 0x1000000bf 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000000bf 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xc3 (h : Cursor memcmpCode origin s 0xc3) :
    ∃ t, Cursor memcmpCode origin t 0xc6 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := exec h 0xc6
    (sub_r32_r32_rex_effect_step 0x1000000c3 0x44 0xc0 (by decide) (by decide))
    (sub_r32_r32_rex_effect_exact 0x1000000c3 0x44 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xc9 (h : Cursor strlenCode origin s 0xc9) :
    ∃ t, Cursor strlenCode origin t 0xcc ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := exec h 0xcc
    (mov_r64_r64_effect_step 0x1000000c9 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000000c9 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xcc (h : Cursor strlenCode origin s 0xcc) :
    ∃ t, Cursor strlenCode origin t 0xd3 ∧
      gpr t = setReg (gpr s) 0 (-1#64) := by
  obtain ⟨t,go,e⟩ := exec h 0xd3
    (mov_r64_imm32_effect_step 0x1000000cc 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x1000000cc 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xd3 [DataModel σ] (h : Cursor strlenCode origin s 0xd3) (rd : DataReadable s (gpr s 7 + (gpr s 0 <<< 0) + 1) 1) :
    ∃ t, Cursor strlenCode origin t 0xd8 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 7 + (gpr s 0 <<< 0) + 1) 8 == 0) := by
  obtain ⟨t,go,e⟩ := exec h 0xd8
    (cmp_m8_imm8_effect_step_data 0x1000000d3 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000000d3 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 0 <<< 0) + 1) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xd8 (h : Cursor strlenCode origin s 0xd8) :
    ∃ t, Cursor strlenCode origin t 0xdc ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := exec h 0xdc
    (lea_r64_effect_step 0x1000000d8 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000000d8 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xdc [DataModel σ] (h : Cursor strlenCode origin s 0xdc) :
    ∃ t, Cursor strlenCode origin t (if cond s 5 then 0xd3 else 0xde) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h (if cond s 5 then 0xd3 else 0xde)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000dc) (jcc_rel8_effect_step 0x1000000dc 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000dc) (jcc_rel8_effect_exact 0x1000000dc 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xd3 else pcAt 0xde) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xc1 [DataModel σ] [StackModel σ] (h : Cursor memcmpCode origin s 0xc1) :
    ∃ t, Cursor memcmpCode origin t 0xc6 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := exec h 0xc6
    (jmp_rel8_effect_step_data 0x1000000c1 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000000c1 0x3 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable {after : σ} {verdict : Word}
variable {c : Region} {i j k : Nat}
variable [DataModel σ] [StackModel σ]
variable {raw out xs : Bytes}
variable {x y : UInt8} {ys rest : Bytes}

def libFixed : List Reg := [3,4,12,13,14,15]

structure LibAt (c : Region) (s t : X86.State σ) (i : Nat) (m : σ) : Prop
    extends Binary.Site c t i where
  path : LocalPath c s t
  mem : t.external = m
  sp : stackPtr t = pushAddr s
  saved : ∀ j ∈ ([3,12,13,14,15] : List Reg), gpr t j = gpr s j

omit [StackModel σ] [DataModel σ] in
theorem LibAt.move (h : LibAt c s t i after) (p : Cursor c t u j)
    (eq : ∀ r ∈ libFixed, gpr u r = gpr t r) : LibAt c s u j after := by
  refine ⟨p.toSite,h.path.join p.route,p.mem.trans h.mem,(eq 4 (by decide)).trans h.sp,?_⟩
  intro r hr
  have incl : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ∈ libFixed := by decide
  exact (eq r (incl r hr)).trans (h.saved r hr)

theorem libEnter (h : Binary.Site c s i) (l : LibLayout c s) (next pc : Nat)
    (mov : ∀ {a : X86.State σ}, Cursor c a a next →
      ∃ b, Cursor c a b pc ∧ gpr b = setReg (gpr a) 5 (gpr a 4))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x55])
    (dest : pcAt i + 1 = pcAt next)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ t, LibAt c s t pc (libSpill s) ∧ ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
  obtain ⟨a,w⟩ := h.pushReg l.room next 5 1
    (push_r64_effect_step_data (pcAt i) 0x55 (by decide))
    (push_r64_effect_exact_data (pcAt i) 0x55 (by decide)) base bytes dest
  have site : Binary.Site c a next := ⟨w.ready,w.rip,h.wide,l.code a w.mem⟩
  obtain ⟨t,p,g⟩ := mov site.start
  have keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r := by
    intro r n m; rw [g,setReg,ite_eq_right m]; exact w.keep r (by simpa using n)
  refine ⟨t,⟨p.toSite,.cons (by rw [Member,h.rip]; exact range) w.step p.route,
    p.mem.trans w.mem,?_,?_⟩,keep⟩
  · change gpr t 4 = _; rw [g]; exact w.sp
  · intro r hr
    have free : ∀ x ∈ ([3,12,13,14,15] : List Reg), x ≠ 4 ∧ x ≠ 5 := by decide
    exact keep r (free r hr).1 (free r hr).2

theorem libLeave (h : LibAt c s t i after) (l : LibMemory c s after) (j : Nat)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0x5d])
    (dest : pcAt i + 1 = pcAt j)
    (retBase : pcAt c.base + BitVec.ofNat 64 (j-c.base) = pcAt j)
    (retByte : (c.bytes.drop (j-c.base)).take 1 = [0xc3])
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (last : (pcAt c.base).toNat ≤ (pcAt j).toNat ∧
      (pcAt j).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ u, Returned c s u after (gpr t 0) := by
  obtain ⟨slot,val,ra,tar⟩ := l.slot t h.mem
  have top : stackTop t = gpr s 5 := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,val]
  obtain ⟨d,rd,ip,pop⟩ := h.toSite.popReg (by rw [h.sp]; exact slot) j 5 1
    (pop_r64_effect_step_data (pcAt i) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt i) 0x5d (by decide)) base bytes dest
  have sp : stackPtr d = stackPtr s := by rw [pop.rsp,h.sp,pushAddr]; exact BitVec.sub_add_cancel _ _
  have target : stackTop d = stackTop s := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,sp,tar]
  have ds : Binary.Site c d j := ⟨rd,ip,h.wide,CodeIn.of_external_eq pop.mem h.text⟩
  obtain ⟨u,r⟩ := ret ds (by rw [sp]; exact ra.of_external_eq pop.mem)
    (by rw [target]; exact l.target) retBase retByte
  have path := h.path.join (u := u) (.cons (by rw [Member,h.rip]; exact range) pop.step
       (.cons (by rw [Member,ip]; exact last) r.step (.nil _)))
  refine ⟨u,.start path,r.rip.trans target,r.ready,by rw [r.rsp,sp],r.mem.trans (pop.mem.trans h.mem),
    ?_,(r.keep 0 (by decide)).trans (pop.keep 0 (by decide))⟩
  intro x hx
  obtain ⟨notsp,other⟩ := (show ∀ j ∈ preserved, j ≠ 4 ∧
    (j = 5 ∨ j ∈ ([3,12,13,14,15] : List Reg)) by decide) x hx
  rw [r.keep x (by simpa using notsp)]
  by_cases isbp : x = 5
  · subst x; exact pop.set.trans top
  · rw [pop.keep x (by simp; exact ⟨notsp,isbp⟩),h.saved x (other.resolve_left isbp)]

omit [StackModel σ] [DataModel σ] in
theorem LibAt.scratch (h : LibAt c s t i after) (p : Cursor c t u j)
    (eq : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 6 → r ≠ 7 → r ≠ 8 → gpr u r = gpr t r) :
    LibAt c s u j after := by
  apply h.move p
  intro r hr
  simp only [libFixed,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with a | a | a | a | a | a <;> subst r <;> apply eq <;> decide

omit [StackModel σ] in
theorem cMove {a : Word} (h : CStringAt t a xs) (eq : u.external = t.external) :
    CStringAt u a xs := ⟨sameBytes h.src eq,h.clean⟩

omit [StackModel σ] in
theorem cNext {a : Word} (h : CStringAt t a (x::xs)) (eq : u.external = t.external) :
    CStringAt u (a+1) xs :=
  ⟨sameBytes (h.src.cut (d := [x]) (raw := xs ++ [0])) eq,
    fun e => h.clean (List.mem_cons_of_mem _ e)⟩

omit [StackModel σ] in
theorem cByte {a : Word} (h : CStringAt t a xs) : DataReadable t (a+0) 1 ∧
    memLoad t.external (a+0) 8 = (xs.headD 0).toBitVec := by
  refine ⟨h.src.read 0 (by simp),?_⟩
  have v := resident8 h.src.data 0 (by simp)
  cases xs <;> exact v

omit [Bindings] in
theorem byteEq : ∀ b : UInt8, (b.toBitVec == 0) = decide (b = 0) := by decide

omit [StackModel σ] in
theorem strlenLoop (h : LibAt strlenCode s t 0xd3 (libSpill s))
    (src : CStringAt t (bump (gpr t 7) k) xs) (idx : gpr t 0 + 1 = BitVec.ofNat 64 k) :
    ∃ u, LibAt strlenCode s u 0xde (libSpill s) ∧ gpr u 0 = BitVec.ofNat 64 (k+xs.length) := by
  induction xs generalizing k t
  all_goals
    have addr : gpr t 7 + (gpr t 0 <<< 0) + 1 = bump (gpr t 7) k + 0 := by
      rw [BitVec.shiftLeft_zero,BitVec.add_assoc,idx,bump]; exact (BitVec.add_zero _).symm
    obtain ⟨a,pa,ga,fa⟩ := xd3 h.toSite.start (by rw [addr]; exact (cByte src).1)
    obtain ⟨b,pb,gb,fb⟩ := xd8 pa
    obtain ⟨d,pd,gd⟩ := xdc pb
    have hd := h.scratch pd (by intro r ne _ _ _ _; rw [gd,gb,ga,setReg,ite_eq_right ne])
    have count : gpr d 0 = BitVec.ofNat 64 k := by rw [gd,gb,ga,idx]; rfl
    rw [fb,fa,addr,(cByte src).2,byteEq] at hd
    first
    | exact ⟨d,hd,count⟩
    | rename_i b' ys ih
      have nz : b' ≠ 0 := fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,decide_eq_false nz] at hd
      have next : CStringAt d (bump (gpr d 7) (k+1)) ys := by
        rw [gd,gb,ga,bump_add]
        exact cNext src pd.mem
      obtain ⟨u,hu,v⟩ := ih hd next (by rw [count,BitVec.ofNat_add]; rfl)
      rw [List.length_cons,show k + (ys.length + 1) = k+1+ys.length by omega]
      exact ⟨u,hu,v⟩

theorem strlen_ret (h : Binary.Site strlenCode s 0xc8) (l : LibLayout strlenCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s → CStringAt t (gpr s 7) xs) :
    ∃ u, Returned strlenCode s u (libSpill s) (BitVec.ofNat 64 xs.length) := by
  obtain ⟨a,ha,keep⟩ := libEnter h l 0xc9 0xcc (fun p => xc9 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := xcc ha.toSite.start
  have hd := ha.scratch pb (by intro r n _ _ _ _; rw [gb,setReg,ite_eq_right n])
  have ptr : gpr b 7 = gpr s 7 := by rw [gb]; exact keep 7 (by decide) (by decide)
  obtain ⟨e,he,val⟩ := strlenLoop (k := 0) (xs := xs) hd
    (by rw [bump_zero,ptr]; exact src b hd.mem) (by rw [gb]; change -1#64 + 1 = 0#64; decide)
  obtain ⟨u,hu⟩ := libLeave he l.toLibMemory 0xdf rfl rfl rfl rfl rfl
  rw [val,Nat.zero_add] at hu
  exact ⟨u,hu⟩

omit [Bindings] in
theorem subByte (x y : UInt8) :
    word32 x.toNat - word32 y.toNat = 0 ↔ x = y := by
  constructor
  · intro eq
    have q := BitVec.sub_add_cancel (word32 x.toNat) (word32 y.toNat)
    rw [eq] at q
    have same : word32 x.toNat = word32 y.toNat := q.symm.trans (BitVec.zero_add _)
    have e := congrArg BitVec.toNat same
    rw [natWord32 (by have := x.toNat_lt; omega),natWord32 (by have := y.toNat_lt; omega)] at e
    exact UInt8.toNat_inj.mp e
  · intro e; subst y; exact BitVec.sub_self _

omit [Bindings] in
theorem countCompare {i j : Nat} (low : i ≤ j) (small : j < 2^64) :
    (BitVec.ofNat 64 j == BitVec.ofNat 64 i) = decide (j = i) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have q := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega)] at q
    exact q
  · intro eq; rw [eq]

theorem memcmpEnd (l : LibLayout memcmpCode s) (h : LibAt memcmpCode s t 0xbf (libSpill s)) :
    CompareResult memcmpCode s [] [] := by
  obtain ⟨a,pa,ga⟩ := xbf h.toSite.start
  obtain ⟨b,pb,gb⟩ := xc1 pa
  have ha := h.scratch pb (by intro r n _ _ _ _; rw [gb,ga,setReg,ite_eq_right n])
  obtain ⟨u,hu⟩ := libLeave ha l.toLibMemory 0xc7 rfl rfl rfl rfl rfl
  rw [gb,ga,BitVec.xor_self] at hu
  exact ⟨u,0,hu,by simp⟩

private theorem memcmpLoop (l : LibLayout memcmpCode s)
    (h : LibAt memcmpCode s t (if xs = [] then 0xbf else 0xa9) (libSpill s))
    (left : ByteSource t (bump (gpr t 7) k) xs) (right : ByteSource t (bump (gpr t 6) k) ys)
    (idx : xs ≠ [] → gpr t 1 = BitVec.ofNat 64 k)
    (len : gpr t 2 = BitVec.ofNat 64 (k+xs.length))
    (small : k + xs.length < 2^64) (eq : xs.length = ys.length) :
    CompareResult memcmpCode s xs ys := by
  induction xs generalizing k t ys with
  | nil =>
    have empty : ys = [] := by simpa using eq.symm
    subst ys; exact memcmpEnd l h
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at eq
      rw [List.length_cons] at small len
      rw [ite_eq_right (by simp)] at h
      specialize idx (by simp)
      have ptr : gpr t 7 + (gpr t 1 <<< 0) + 0 = bump (gpr t 7) k + 0 := by
        rw [BitVec.shiftLeft_zero,idx]; rfl
      obtain ⟨a,pa,ga⟩ := xa9 h.toSite.start (by rw [ptr]; exact (readFirst left).1)
      have ptr' : gpr a 6 + (gpr a 1 <<< 0) + 0 = bump (gpr t 6) k + 0 := by
        rw [BitVec.shiftLeft_zero,ga]
        change gpr t 6 + gpr t 1 + 0 = _
        rw [idx]; rfl
      have src := readFirst (sameBytes right pa.mem)
      obtain ⟨b,pb,gb⟩ := xad pa (by rw [ptr']; exact src.1)
      obtain ⟨d,pd,gd,fd⟩ := xb2 pb
      obtain ⟨e,pe,ge⟩ := xb5 pd
      have xval : gpr b 0 = x.toBitVec.setWidth 64 := by rw [gb,ga,ptr,(readFirst left).2]; rfl
      have yval : gpr b 8 = y.toBitVec.setWidth 64 := by rw [gb,ptr',src.2]; rfl
      rw [fd,octet,octet,xval,yval,octet_wide,octet_wide,octetEq] at pe
      by_cases same : x = y
      · subst y
        rw [decide_eq_true rfl] at pe
        obtain ⟨f,pf,gf⟩ := xb7 pe
        obtain ⟨g,pg,gg,fg⟩ := xba pf
        obtain ⟨u,pu,gu⟩ := xbd pg
        have count : gpr f 2 = BitVec.ofNat 64 (k+1+xs.length) := by
          rw [gf,ge,gd,gb,ga,show k+1+xs.length = k+(xs.length+1) by omega]; exact len
        have next : gpr f 1 = BitVec.ofNat 64 (k+1) := by
          rw [gf,ge,gd,gb,ga,BitVec.ofNat_add]; exact congrArg (· + (1 : Word)) idx
        have step : (if cond g 5 then 0xa9 else 0xbf : Nat) =
            if xs = [] then 0xbf else 0xa9 := by
          rw [fg,count,next,countCompare (by omega) (by omega)]
          cases xs with
          | nil => simp
          | cons => simp
        rw [step] at pu
        have hu := h.scratch pu (by
          intro r n0 n1 _ _ n8
          rw [gu,gg,gf,ge,gd,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n1,ite_eq_right n8])
        have lhs : ByteSource u (bump (gpr u 7) (k+1)) xs := by
          rw [gu,gg,gf,ge,gd,gb,ga,bump_add]
          exact sameBytes (left.cut (d := [x]) (raw := xs)) pu.mem
        have rhs : ByteSource u (bump (gpr u 6) (k+1)) ys := by
          rw [gu,gg,gf,ge,gd,gb,ga,bump_add]
          exact sameBytes (right.cut (d := [x]) (raw := ys)) pu.mem
        have go := ih hu lhs rhs (by intro _; rw [gu,gg,next]) (by rw [gu,gg,count]) (by omega) eq
        simpa only [CompareResult,List.cons.injEq,true_and] using go
      rw [decide_eq_false same] at pe
      obtain ⟨f,pf,gf⟩ := xc3 pe
      have hf := h.scratch pf (by
        intro r n0 _ _ _ n8
        rw [gf,ge,gd,gb,ga]; simp only [setReg,ite_eq_right n0,ite_eq_right n8])
      obtain ⟨u,hu⟩ := libLeave hf l.toLibMemory 0xc7 rfl rfl rfl rfl rfl
      have a0 : dword e 0 = word32 x.toNat := by rw [dword,ge,gd,xval,byte32]
      have a8 : dword e 8 = word32 y.toNat := by rw [dword,ge,gd,yval,byte32]
      rw [gf,a0,a8] at hu
      exact ⟨u,word32 x.toNat - word32 y.toNat,hu,by rw [subByte]; simp [same]⟩

theorem memcmp_ret (h : Binary.Site memcmpCode s 0x9e) (l : LibLayout memcmpCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s →
      ByteSource t (gpr s 7) xs ∧ ByteSource t (gpr s 6) ys)
    (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) (eq : xs.length = ys.length) :
    CompareResult memcmpCode s xs ys := by
  obtain ⟨a,ha,keep⟩ := libEnter h l 0x9f 0xa2 (fun p => x9f p) rfl rfl rfl
  obtain ⟨b,pb,gb,fb⟩ := xa2 ha.toSite.start
  obtain ⟨d,pd,gd⟩ := xa5 pb
  rw [fb,keep 2 (by decide) (by decide),len] at pd
  by_cases empty : xs = []
  · subst xs
    have nil : ys = [] := by simpa using eq.symm
    subst ys
    exact memcmpEnd l (ha.scratch pd (by intro r _ _ _ _ _; rw [gd,gb]))
  rw [countNonzero (List.length_pos_iff.mpr empty) small] at pd
  obtain ⟨e,pe,ge⟩ := xa7 pd
  have he := ha.scratch pe (by intro r _ n _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n])
  obtain ⟨left,right⟩ := src e he.mem
  refine memcmpLoop (k := 0) (t := e) l ?_ ?_ ?_ ?_ ?_ ?_ eq
  · rw [ite_eq_right empty]; exact he
  · rw [bump_zero,ge,gd,gb]; rw [← keep 7 (by decide) (by decide)] at left; exact left
  · rw [bump_zero,ge,gd,gb]; rw [← keep 6 (by decide) (by decide)] at right; exact right
  · intro _; rw [ge,BitVec.xor_self]; rfl
  · rw [ge,gd,gb,Nat.zero_add]; exact (keep 2 (by decide) (by decide)).trans len
  · omega

private structure WriteAt (c : Region) (s t : X86.State σ) (xs : Bytes) (i k : Nat) : Prop
    extends LibAt c s t i (writePrefix s xs k) where
  dest : gpr t 0 = gpr s 7
  src : gpr t 6 = gpr s 6
  idx : gpr t 1 = BitVec.ofNat 64 k
  len : gpr t 2 = BitVec.ofNat 64 xs.length

omit [StackModel σ] in
private theorem WriteAt.put {r : Reg} (h : WriteAt c s t xs i k)
    (l : WriteLayout c s xs) (lt : k < xs.length)
    (byte : octet t r = (xs[k]?.getD 0).toBitVec)
    (store : Binary.Site c t i → DataWritable t (gpr t 0 + (gpr t 1 <<< 0) + 0) 1 →
      ∃ a, PutBlock t a j (gpr t 0 + (gpr t 1 <<< 0) + 0) (octet t r))
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ u, LibAt c s u j (writePrefix s xs (k+1)) ∧ gpr u = gpr t := by
  have addr : gpr t 0 + (gpr t 1 <<< 0) + 0 = bump (gpr s 7) k := by
    rw [h.dest,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨u,w⟩ := store h.toSite (by rw [addr]; exact l.write k lt t h.mem)
  have mem : u.external = writePrefix s xs (k+1) := by
    rw [w.mem,addr,byte,h.mem,writePrefix]
  refine ⟨u,⟨⟨w.ready,w.rip,h.wide,l.text (k+1) lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.next (.nil _)),mem,?_,?_⟩,w.regs⟩
  · change gpr u 4 = _; rw [w.regs]; exact h.sp
  · rw [w.regs]; exact h.saved

omit [StackModel σ] [DataModel σ] in
private theorem writeLoop {entry last : Nat}
    (one : ∀ {a : X86.State σ} {q : Nat}, WriteAt c s a xs entry q → q < xs.length →
      ∃ b, WriteAt c s b xs (if q+1 = xs.length then last else entry) (q+1))
    (h : WriteAt c s t xs entry k) (lt : k < xs.length) :
    ∃ u, LibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
  suffices go : ∀ n q, q+n+1 = xs.length → ∀ a, WriteAt c s a xs entry q →
      ∃ u, LibAt c s u last (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 from
    go (xs.length-k-1) k (by omega) t h
  intro n
  induction n with
  | zero =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_left (by omega)] at hb
    exact ⟨b,by rw [← len]; exact hb.toLibAt,hb.dest⟩
  | succ n ih =>
    intro q len a ha
    obtain ⟨b,hb⟩ := one ha (by omega)
    rw [ite_eq_right (by omega)] at hb
    exact ih (q+1) (by omega) b hb

omit [Bindings] in
private theorem copyBranch {n k : Nat} (lt : k < n) (small : n < 2^64) (first last : Nat) :
    (if !(BitVec.ofNat 64 n == BitVec.ofNat 64 k + 1) then first else last) =
      if k+1 = n then last else first := by
  rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k+1) by rw [BitVec.ofNat_add]; rfl,
    countCompare lt small]
  by_cases ok : k+1 = n
  · rw [decide_eq_true ok.symm,ite_eq_left ok]; rfl
  · rw [decide_eq_false (Ne.symm ok),ite_eq_right ok]; rfl

omit [StackModel σ] in
private theorem memcpyStep (l : WriteLayout memcpyCode s xs) (input : CopyInput s xs)
    (small : xs.length < 2^64) (h : WriteAt memcpyCode s t xs 0x2d k) (lt : k < xs.length) :
    ∃ u, WriteAt memcpyCode s u xs (if k+1 = xs.length then 0x3d else 0x2d) (k+1) := by
  obtain ⟨rd,val⟩ := input k lt t h.mem
  have ptr : gpr t 6 + (gpr t 1 <<< 0) + 0 = bump (gpr s 6) k := by
    rw [h.src,h.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := x2d h.toSite.start (by rw [ptr]; exact rd)
  have ha : WriteAt memcpyCode s a xs 0x31 k := by
    refine ⟨h.toLibAt.scratch pa ?_,?_,?_,?_,?_⟩
    · intro r _ _ _ n _; rw [ga,setReg,ite_eq_right n]
    · rw [ga]; exact h.dest
    · rw [ga]; exact h.src
    · rw [ga]; exact h.idx
    · rw [ga]; exact h.len
  have byte : octet a 7 = (xs[k]?.getD 0).toBitVec := by rw [octet,ga,ptr,val]; exact narrow _ _
  obtain ⟨b,hb,gb⟩ := ha.put l lt byte x31
  obtain ⟨d,pd,gd⟩ := x35 hb.toSite.start
  obtain ⟨e,pe,ge,fe⟩ := x38 pd
  obtain ⟨u,pu,gu⟩ := x3b pe
  have count : gpr d 2 = BitVec.ofNat 64 xs.length := by rw [gd,gb,ga]; exact h.len
  have idx : gpr d 1 = BitVec.ofNat 64 k + 1 := by
    rw [gd,gb,ga]; exact congrArg (· + (1 : Word)) h.idx
  rw [fe,count,idx,copyBranch lt small] at pu
  refine ⟨u,hb.scratch pu ?_,?_,?_,?_,?_⟩
  · intro r _ n _ _ _; rw [gu,ge,gd,setReg,ite_eq_right n]
  · rw [gu,ge,gd,gb,ga]; exact h.dest
  · rw [gu,ge,gd,gb,ga]; exact h.src
  · rw [gu,ge,idx,BitVec.ofNat_add]; rfl
  · rw [gu,ge,count]

theorem memcpy_ret (h : Binary.Site memcpyCode s 0x1f) (l : WriteLayout memcpyCode s xs)
    (input : CopyInput s xs) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) :
    ∃ u, Returned memcpyCode s u (writePrefix s xs xs.length) (gpr s 7) := by
  obtain ⟨a,ha,keep⟩ := libEnter h l.toLibLayout 0x20 0x23 (fun p => x20 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x23 ha.toSite.start
  obtain ⟨d,pd,gd,fd⟩ := x26 pb
  obtain ⟨e,pe,ge⟩ := x29 pd
  have count : gpr b 2 = BitVec.ofNat 64 xs.length := by rw [gb]; exact (keep 2 (by decide) (by decide)).trans len
  have dst : gpr e 0 = gpr s 7 := by rw [ge,gd,gb]; exact keep 7 (by decide) (by decide)
  rw [fd,count] at pe
  have done : ∃ u, LibAt memcpyCode s u 0x3d (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
    by_cases empty : xs.length = 0
    · rw [empty] at pe ⊢
      exact ⟨e,ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n]),dst⟩
    have pos := Nat.pos_of_ne_zero empty
    rw [countNonzero pos small] at pe
    obtain ⟨f,pf,gf⟩ := x2b pe
    have hg : WriteAt memcpyCode s f xs 0x2d 0 := by
      refine ⟨ha.scratch pf ?_,?_,?_,?_,?_⟩
      · intro r n m _ _ _; rw [gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m]
      · rw [gf]; exact dst
      · rw [gf,ge,gd,gb]; exact keep 6 (by decide) (by decide)
      · rw [gf,BitVec.xor_self]; rfl
      · rw [gf,ge,gd]; exact count
    exact writeLoop (fun state more => memcpyStep l input small state more) hg pos
  obtain ⟨z,hz,val⟩ := done
  obtain ⟨u,hu⟩ := libLeave hz l.finish 0x3e rfl rfl rfl rfl rfl
  rw [val] at hu
  exact ⟨u,hu⟩

omit [StackModel σ] in
private theorem memsetStep (l : WriteLayout memsetCode s xs) (input : ∀ b ∈ xs, b.toBitVec = octet s 6)
    (small : xs.length < 2^64) (h : WriteAt memsetCode s t xs 0x90 k) (lt : k < xs.length) :
    ∃ u, WriteAt memsetCode s u xs (if k+1 = xs.length then 0x9c else 0x90) (k+1) := by
  have byte : octet t 6 = (xs[k]?.getD 0).toBitVec := by
    rw [octet,h.src,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (input _ (List.getElem_mem lt)).symm
  obtain ⟨b,hb,gb⟩ := h.put l lt byte x90
  obtain ⟨d,pd,gd⟩ := x94 hb.toSite.start
  obtain ⟨e,pe,ge,fe⟩ := x97 pd
  obtain ⟨u,pu,gu⟩ := x9a pe
  have count : gpr d 2 = BitVec.ofNat 64 xs.length := by rw [gd,gb]; exact h.len
  have idx : gpr d 1 = BitVec.ofNat 64 k + 1 := by
    rw [gd,gb]; exact congrArg (· + (1 : Word)) h.idx
  rw [fe,count,idx,copyBranch lt small] at pu
  refine ⟨u,hb.scratch pu ?_,?_,?_,?_,?_⟩
  · intro r _ n _ _ _; rw [gu,ge,gd,setReg,ite_eq_right n]
  · rw [gu,ge,gd,gb]; exact h.dest
  · rw [gu,ge,gd,gb]; exact h.src
  · rw [gu,ge,idx,BitVec.ofNat_add]; rfl
  · rw [gu,ge,count]

theorem memset_ret (h : Binary.Site memsetCode s 0x82) (l : WriteLayout memsetCode s xs)
    (input : ∀ b ∈ xs, b.toBitVec = octet s 6) (len : gpr s 2 = BitVec.ofNat 64 xs.length) (small : xs.length < 2^64) :
    ∃ u, Returned memsetCode s u (writePrefix s xs xs.length) (gpr s 7) := by
  obtain ⟨a,ha,keep⟩ := libEnter h l.toLibLayout 0x83 0x86 (fun p => x83 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := x86 ha.toSite.start
  obtain ⟨d,pd,gd,fd⟩ := x89 pb
  obtain ⟨e,pe,ge⟩ := x8c pd
  have count : gpr b 2 = BitVec.ofNat 64 xs.length := by rw [gb]; exact (keep 2 (by decide) (by decide)).trans len
  have dst : gpr e 0 = gpr s 7 := by rw [ge,gd,gb]; exact keep 7 (by decide) (by decide)
  rw [fd,count] at pe
  have done : ∃ u, LibAt memsetCode s u 0x9c (writePrefix s xs xs.length) ∧ gpr u 0 = gpr s 7 := by
    by_cases empty : xs.length = 0
    · rw [empty] at pe ⊢
      exact ⟨e,ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n]),dst⟩
    have pos := Nat.pos_of_ne_zero empty
    rw [countNonzero pos small] at pe
    obtain ⟨f,pf,gf⟩ := x8e pe
    have hg : WriteAt memsetCode s f xs 0x90 0 := by
      refine ⟨ha.scratch pf ?_,?_,?_,?_,?_⟩
      · intro r n m _ _ _; rw [gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m]
      · rw [gf]; exact dst
      · rw [gf,ge,gd,gb]; exact keep 6 (by decide) (by decide)
      · rw [gf,BitVec.xor_self]; rfl
      · rw [gf,ge,gd]; exact count
    exact writeLoop (fun state more => memsetStep l input small state more) hg pos
  obtain ⟨z,hz,val⟩ := done
  obtain ⟨u,hu⟩ := libLeave hz l.finish 0x9d rfl rfl rfl rfl rfl
  rw [val] at hu
  exact ⟨u,hu⟩

end JobChannel.HTTPS.Agent.ServiceElf.Ulib
