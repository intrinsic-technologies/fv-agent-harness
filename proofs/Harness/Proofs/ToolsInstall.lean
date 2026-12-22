import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.ToolsElfInvoke
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.MovStore
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ToolsEffects
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent.ToolsElf
open JobChannel.Controller (word natWord natWord32 widen32 shrink32)
open _root_.JobChannel.Harness (Frame literal)
open _root_.JobChannel.Harness.Tools (Action UnderWork)
open _root_.JobChannel.Harness.Workspace (Attempt Choices Request)

def installer : Region := ⟨0x1750,
   [0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x48,0x83,0xec,
    0x18,0x41,0xbc,0x01,0x00,0x00,0x00,0x31,0xdb,0x0f,0x1f,0x80,0x00,0x00,0x00,0x00,
    0x49,0x89,0xde,0x49,0xc1,0xe6,0x05,0x48,0x8d,0x05,0xa2,0xa8,0x00,0x00,0x4d,0x8b,
    0x3c,0x06,0x4c,0x89,0xff,0xe8,0xe6,0xf7,0xff,0xff,0x49,0x89,0xc5,0x31,0xc0,0x49,
    0x81,0xfd,0xff,0x00,0x00,0x00,0x76,0x18,0x31,0xc9,0x84,0xc9,0x0f,0x85,0xd1,0x00,
    0x00,0x00,0xe9,0xdc,0x00,0x00,0x00,0x66,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00,
    0xba,0x06,0x00,0x00,0x00,0x4c,0x89,0xff,0x48,0x8d,0x35,0x4f,0x19,0x00,0x00,0xe8,
    0xfc,0xf7,0xff,0xff,0x85,0xc0,0x74,0x07,0x31,0xc9,0xe9,0x9e,0x00,0x00,0x00,0x44,
    0x89,0x65,0xd4,0x49,0x8d,0x55,0x01,0x4c,0x8d,0x25,0xf2,0xa8,0x02,0x00,0x4c,0x89,
    0xe7,0x4c,0x89,0x7d,0xc8,0x4c,0x89,0xfe,0xe8,0x03,0xf7,0xff,0xff,0x49,0x83,0xfd,
    0x07,0x72,0x4f,0x4c,0x89,0xe6,0x41,0xbc,0x06,0x00,0x00,0x00,0xeb,0x16,0x66,0x90,
    0x48,0x8d,0x35,0xc9,0xa8,0x02,0x00,0x41,0xc6,0x04,0x34,0x2f,0x49,0xff,0xc4,0x4d,
    0x39,0xe5,0x74,0x2e,0x41,0x80,0x3c,0x34,0x2f,0x75,0xf1,0x41,0xc6,0x04,0x34,0x00,
    0xbf,0x0c,0x00,0x00,0x00,0xba,0xed,0x01,0x00,0x00,0xe8,0x21,0x0a,0x00,0x00,0x48,
    0x85,0xc0,0x79,0xcc,0x48,0x83,0xf8,0xef,0x74,0xc6,0x31,0xc9,0x44,0x8b,0x65,0xd4,
    0xeb,0x2b,0x48,0x8d,0x05,0xd7,0xa7,0x00,0x00,0x41,0x8b,0x74,0x06,0x08,0x49,0x8b,
    0x54,0x06,0x10,0x49,0x8b,0x4c,0x06,0x18,0x48,0x8b,0x7d,0xc8,0xe8,0x6f,0x09,0x00,
    0x00,0x85,0xc0,0x44,0x8b,0x65,0xd4,0x44,0x0f,0x44,0xe0,0xb1,0x01,0x31,0xc0,0x84,
    0xc9,0x74,0x10,0x48,0xff,0xc3,0x44,0x89,0xe0,0x48,0x83,0xfb,0x04,0x0f,0x85,0xed,
    0xfe,0xff,0xff,0x48,0x83,0xc4,0x18,0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,
    0x5d,0xc3]⟩

theorem installerFound : installer.found image := setupFound

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem at1770 (h : ToolsTrace.Cursor installer origin s 0x1770) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1773 ∧
      gpr t = setReg (gpr s) 14 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1773
    (mov_r64_r64_effect_step 0x100001770 0x49 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001770 0x49 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem at1773 (h : ToolsTrace.Cursor installer origin s 0x1773) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1777 ∧
      gpr t = setReg (gpr s) 14 (gpr s 14 <<< 5) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1777
    (shl_r64_imm8_effect_step 0x100001773 0x49 0xe6 0x5 (by decide) (by decide) (by decide))
    (shl_r64_imm8_effect_exact 0x100001773 0x49 0xe6 0x5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

private theorem at1777 (h : ToolsTrace.Cursor installer origin s 0x1777) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x177e ∧
      gpr t = setReg (gpr s) 0 (0x10000c020) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x177e
    (lea_r64_effect_step 0x100001777 0x48 (by decide) 0 (.rip 0xa8a2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001777 0x48 (by decide) 0 (.rip 0xa8a2) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at177e [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x177e)
    (read : DataReadable s (gpr s 14 + (gpr s 0 <<< 0) + 0x0) 8) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1782 ∧
      gpr t = setReg (gpr s) 15 ((memLoad s.external (gpr s 14 + (gpr s 0 <<< 0) + 0x0) 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1782
    (mov_r64_m64_effect_step_data 0x10000177e 0x4d (by decide) 7 (.sib 14 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000177e 0x4d (by decide) 7 (.sib 14 (some 0) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem at1782 (h : ToolsTrace.Cursor installer origin s 0x1782) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1785 ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1785
    (mov_r64_r64_effect_step 0x100001782 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001782 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem call1785_traced [DataModel σ] [StackModel σ] (h : Binary.Site installer s 0x1785)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0xf70 (pcAt 0x178a) :=
  ToolsTrace.direct h room 0xf70 0x178a 0xfffff7e6 rfl rfl rfl rfl (by decide)

private theorem at178a (h : ToolsTrace.Cursor installer origin s 0x178a) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x178d ∧
      gpr t = setReg (gpr s) 13 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x178d
    (mov_r64_r64_effect_step 0x10000178a 0x49 0xc5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000178a 0x49 0xc5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem at178d (h : ToolsTrace.Cursor installer origin s 0x178d) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x178f ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x178f
    (xor_r32_r32_effect_step 0x10000178d 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000178d 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem at178f (h : ToolsTrace.Cursor installer origin s 0x178f) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1796 ∧
      gpr t = gpr s ∧
      cond t 6 = decide ((gpr s 13).toNat ≤ (0xff#64).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1796
    (cmp_r64_imm32_effect_step 0x10000178f 0x49 0xfd 0xff (by decide) (by decide) (by decide))
    (cmp_r64_imm32_effect_exact 0x10000178f 0x49 0xfd 0xff (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 13) (0xff#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_6,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]

private theorem at1796 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1796) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 6 then 0x17b0 else 0x1798) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 6 then 0x17b0 else 0x1798)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001796) (jcc_rel8_effect_step 0x100001796 6 0x18) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001796) (jcc_rel8_effect_exact 0x100001796 6 0x18) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 6 then pcAt 0x17b0 else pcAt 0x1798) = _; cases cond s 6 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at17b0 (h : ToolsTrace.Cursor installer origin s 0x17b0) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17b5 ∧
      gpr t = setReg (gpr s) 2 (0x6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17b5
    (mov_r32_imm32_effect_step 0x1000017b0 0xba (by decide) 0x6)
    (mov_r32_imm32_effect_exact 0x1000017b0 0xba (by decide) 0x6)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at17b5 (h : ToolsTrace.Cursor installer origin s 0x17b5) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17b8 ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17b8
    (mov_r64_r64_effect_step 0x1000017b5 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017b5 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at17b8 (h : ToolsTrace.Cursor installer origin s 0x17b8) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17bf ∧
      gpr t = setReg (gpr s) 6 (0x10000310e) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17bf
    (lea_r64_effect_step 0x1000017b8 0x48 (by decide) 6 (.rip 0x194f) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000017b8 0x48 (by decide) 6 (.rip 0x194f) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem call17bf_traced [DataModel σ] [StackModel σ] (h : Binary.Site installer s 0x17bf)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0xfc0 (pcAt 0x17c4) :=
  ToolsTrace.direct h room 0xfc0 0x17c4 0xfffff7fc rfl rfl rfl rfl (by decide)

private theorem at17c4 (h : ToolsTrace.Cursor installer origin s 0x17c4) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17c6 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 0) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17c6
    (test_r32_r32_effect_step 0x1000017c4 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x1000017c4 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((dword s 0) &&& (dword s 0)) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at17c6 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x17c6) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 4 then 0x17cf else 0x17c8) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x17cf else 0x17c8)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017c6) (jcc_rel8_effect_step 0x1000017c6 4 0x7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017c6) (jcc_rel8_effect_exact 0x1000017c6 4 0x7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x17cf else pcAt 0x17c8) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem store17cf_traced [DataModel σ] (h : Binary.Site installer s 0x17cf)
    (w : DataWritable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.PutBlock s t 0x17d3 (gpr s 5 + (-0x2c#64)) (dword s 12) := by
  refine ToolsTrace.putBlock (n := 32) h 0x17d3 w (dword s 12)
    (mov_m32_r32_effect_step_data 0x1000017cf 0x44 (by decide) 4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_m32_r32_effect_exact_data 0x1000017cf 0x44 (by decide) 4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM32R32Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM32R32Effect]) rfl)

theorem at17d3 (h : ToolsTrace.Cursor installer origin s 0x17d3) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17d7 ∧
      gpr t = setReg (gpr s) 2 ((gpr s 13 + 0x1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17d7
    (lea_r64_effect_step 0x1000017d3 0x49 (by decide) 2 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000017d3 0x49 (by decide) 2 (.base 13 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem at17d7 (h : ToolsTrace.Cursor installer origin s 0x17d7) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17de ∧
      gpr t = setReg (gpr s) 12 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17de
    (lea_r64_effect_step 0x1000017d7 0x4c (by decide) 4 (.rip 0x2a8f2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000017d7 0x4c (by decide) 4 (.rip 0x2a8f2) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at17de (h : ToolsTrace.Cursor installer origin s 0x17de) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17e1 ∧
      gpr t = setReg (gpr s) 7 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17e1
    (mov_r64_r64_effect_step 0x1000017de 0x4c 0xe7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017de 0x4c 0xe7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem store17e1_traced [DataModel σ] (h : Binary.Site installer s 0x17e1)
    (w : DataWritable s (gpr s 5 + (-0x38#64)) 8) :
    ∃ t, ToolsTrace.PutBlock s t 0x17e5 (gpr s 5 + (-0x38#64)) (gpr s 15) := by
  refine ToolsTrace.putBlock (n := 64) h 0x17e5 w (gpr s 15)
    (mov_m64_r64_effect_step_data 0x1000017e1 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_m64_r64_effect_exact_data 0x1000017e1 0x4c (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM64R64Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM64R64Effect]) rfl)

theorem at17e5 (h : ToolsTrace.Cursor installer origin s 0x17e5) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17e8 ∧
      gpr t = setReg (gpr s) 6 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17e8
    (mov_r64_r64_effect_step 0x1000017e5 0x4c 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017e5 0x4c 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem call17e8_traced [DataModel σ] [StackModel σ] (h : Binary.Site installer s 0x17e8)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0xef0 (pcAt 0x17ed) :=
  ToolsTrace.direct h room 0xef0 0x17ed 0xfffff703 rfl rfl rfl rfl (by decide)

theorem at17ed (h : ToolsTrace.Cursor installer origin s 0x17ed) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17f1 ∧
      gpr t = gpr s ∧
      cond t 2 = decide ((gpr s 13).toNat < (0x7#64).toNat) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17f1
    (cmp_r64_imm8_effect_step 0x1000017ed 0x49 0xfd 0x7 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x1000017ed 0x49 0xfd 0x7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 13) (0x7#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_2,f,Refine.cmpSpec_CF]

theorem at17f1 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x17f1) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 2 then 0x1842 else 0x17f3) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 2 then 0x1842 else 0x17f3)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000017f1) (jcc_rel8_effect_step 0x1000017f1 2 0x4f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000017f1) (jcc_rel8_effect_exact 0x1000017f1 2 0x4f) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 2 then pcAt 0x1842 else pcAt 0x17f3) = _; cases cond s 2 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at17f3 (h : ToolsTrace.Cursor installer origin s 0x17f3) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17f6 ∧
      gpr t = setReg (gpr s) 6 (gpr s 12) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17f6
    (mov_r64_r64_effect_step 0x1000017f3 0x4c 0xe6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000017f3 0x4c 0xe6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem at17f6 (h : ToolsTrace.Cursor installer origin s 0x17f6) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x17fc ∧
      gpr t = setReg (gpr s) 12 (0x6) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x17fc
    (mov_r32_imm32_rex_effect_step 0x1000017f6 0x41 0xbc (by decide) (by decide) 0x6)
    (mov_r32_imm32_rex_effect_exact 0x1000017f6 0x41 0xbc (by decide) (by decide) 0x6)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

theorem at17fc [DataModel σ] [StackModel σ] (h : ToolsTrace.Cursor installer origin s 0x17fc) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1814 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1814
    (jmp_rel8_effect_step_data 0x1000017fc 0x16 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x1000017fc 0x16 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem at1800 (h : ToolsTrace.Cursor installer origin s 0x1800) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1807 ∧
      gpr t = setReg (gpr s) 6 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1807
    (lea_r64_effect_step 0x100001800 0x48 (by decide) 6 (.rip 0x2a8c9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001800 0x48 (by decide) 6 (.rip 0x2a8c9) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

theorem store1807_traced [DataModel σ] (h : Binary.Site installer s 0x1807)
    (w : DataWritable s (gpr s 12 + (gpr s 6 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x180c (gpr s 12 + (gpr s 6 <<< 0) + 0x0) (47#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x180c w (47#8)
    (mov_m8_imm8_rex_effect_step_data 0x100001807 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x2f)
    (mov_m8_imm8_rex_effect_exact_data 0x100001807 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x2f)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8RexEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8RexEffect]) rfl)

theorem at180c (h : ToolsTrace.Cursor installer origin s 0x180c) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x180f ∧
      gpr t = setReg (gpr s) 12 (gpr s 12 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x180f
    (inc_r64_effect_step 0x10000180c 0x49 0xc4 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x10000180c 0x49 0xc4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl

theorem at180f (h : ToolsTrace.Cursor installer origin s 0x180f) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1812 ∧
      gpr t = gpr s ∧
      cond t 4 = ((gpr s 13) == (gpr s 12)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1812
    (cmp_r64_r64_effect_step 0x10000180f 0x4d 0xe5 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x10000180f 0x4d 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 13) (gpr s 12) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

theorem at1812 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1812) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 4 then 0x1842 else 0x1814) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1842 else 0x1814)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001812) (jcc_rel8_effect_step 0x100001812 4 0x2e) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001812) (jcc_rel8_effect_exact 0x100001812 4 0x2e) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1842 else pcAt 0x1814) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1814 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1814)
    (read : DataReadable s (gpr s 12 + (gpr s 6 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1819 ∧
      gpr t = gpr s ∧
      cond t 5 = !((memLoad s.external (gpr s 12 + (gpr s 6 <<< 0) + 0x0) 8) == (0x2f#8)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1819
    (cmp_m8_imm8_rex_effect_step_data 0x100001814 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x2f)
    (cmp_m8_imm8_rex_effect_exact_data 0x100001814 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x2f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 12 + (gpr s 6 <<< 0) + 0x0) 8) (0x2f#8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at1819 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1819) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 5 then 0x180c else 0x181b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x180c else 0x181b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001819) (jcc_rel8_effect_step 0x100001819 5 0xf1) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001819) (jcc_rel8_effect_exact 0x100001819 5 0xf1) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x180c else pcAt 0x181b) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem store181b_traced [DataModel σ] (h : Binary.Site installer s 0x181b)
    (w : DataWritable s (gpr s 12 + (gpr s 6 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x1820 (gpr s 12 + (gpr s 6 <<< 0) + 0x0) (0#8) := by
  refine ToolsTrace.putBlock (n := 8) h 0x1820 w (0#8)
    (mov_m8_imm8_rex_effect_step_data 0x10000181b 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    (mov_m8_imm8_rex_effect_exact_data 0x10000181b 0x41 (by decide) (.sib 12 (some 6) 0 .none) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8Imm8RexEffect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8Imm8RexEffect]) rfl)

theorem at1820 (h : ToolsTrace.Cursor installer origin s 0x1820) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1825 ∧
      gpr t = setReg (gpr s) 7 (0xc) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1825
    (mov_r32_imm32_effect_step 0x100001820 0xbf (by decide) 0xc)
    (mov_r32_imm32_effect_exact 0x100001820 0xbf (by decide) 0xc)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem at1825 (h : ToolsTrace.Cursor installer origin s 0x1825) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x182a ∧
      gpr t = setReg (gpr s) 2 (0x1ed) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x182a
    (mov_r32_imm32_effect_step 0x100001825 0xba (by decide) 0x1ed)
    (mov_r32_imm32_effect_exact 0x100001825 0xba (by decide) 0x1ed)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

theorem call182a_traced [DataModel σ] [StackModel σ] (h : Binary.Site installer s 0x182a)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x2250 (pcAt 0x182f) :=
  ToolsTrace.direct h room 0x2250 0x182f 0xa21 rfl rfl rfl rfl (by decide)

private theorem at182f (h : ToolsTrace.Cursor installer origin s 0x182f) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1832 ∧
      gpr t = gpr s ∧
      cond t 9 = !(gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1832
    (test_r64_r64_effect_step 0x10000182f 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000182f 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_9,z,BitVec.and_self]

private theorem at1832 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1832) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 9 then 0x1800 else 0x1834) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 9 then 0x1800 else 0x1834)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001832) (jcc_rel8_effect_step 0x100001832 9 0xcc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001832) (jcc_rel8_effect_exact 0x100001832 9 0xcc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 9 then pcAt 0x1800 else pcAt 0x1834) = _; cases cond s 9 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1834 (h : ToolsTrace.Cursor installer origin s 0x1834) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1838 ∧
      gpr t = gpr s ∧
      cond t 4 = ((gpr s 0) == (0xffffffffffffffef#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1838
    (cmp_r64_imm8_effect_step 0x100001834 0x48 0xf8 0xef (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001834 0x48 0xf8 0xef (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0xffffffffffffffef#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at1838 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1838) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 4 then 0x1800 else 0x183a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1800 else 0x183a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001838) (jcc_rel8_effect_step 0x100001838 4 0xc6) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001838) (jcc_rel8_effect_exact 0x100001838 4 0xc6) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1800 else pcAt 0x183a) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1842 (h : ToolsTrace.Cursor installer origin s 0x1842) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1849 ∧
      gpr t = setReg (gpr s) 0 (0x10000c020) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1849
    (lea_r64_effect_step 0x100001842 0x48 (by decide) 0 (.rip 0xa7d7) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001842 0x48 (by decide) 0 (.rip 0xa7d7) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1849 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1849)
    (read : DataReadable s (gpr s 14 + (gpr s 0 <<< 0) + 0x8) 4) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x184e ∧
      gpr t = setReg (gpr s) 6 ((memLoad s.external (gpr s 14 + (gpr s 0 <<< 0) + 0x8) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x184e
    (mov_r32_m32_effect_step_data 0x100001849 0x41 (by decide) 6 (.sib 14 (some 0) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100001849 0x41 (by decide) 6 (.sib 14 (some 0) 0 (.d8 0x8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at184e [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x184e)
    (read : DataReadable s (gpr s 14 + (gpr s 0 <<< 0) + 0x10) 8) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1853 ∧
      gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 14 + (gpr s 0 <<< 0) + 0x10) 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1853
    (mov_r64_m64_effect_step_data 0x10000184e 0x49 (by decide) 2 (.sib 14 (some 0) 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x10000184e 0x49 (by decide) 2 (.sib 14 (some 0) 0 (.d8 0x10)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1853 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1853)
    (read : DataReadable s (gpr s 14 + (gpr s 0 <<< 0) + 0x18) 8) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1858 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 14 + (gpr s 0 <<< 0) + 0x18) 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1858
    (mov_r64_m64_effect_step_data 0x100001853 0x49 (by decide) 1 (.sib 14 (some 0) 0 (.d8 0x18)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001853 0x49 (by decide) 1 (.sib 14 (some 0) 0 (.d8 0x18)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem at1858 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1858)
    (read : DataReadable s (gpr s 5 + (-0x38#64)) 8) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x185c ∧
      gpr t = setReg (gpr s) 7 ((memLoad s.external (gpr s 5 + (-0x38#64)) 64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x185c
    (mov_r64_m64_effect_step_data 0x100001858 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    (mov_r64_m64_effect_exact_data 0x100001858 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem call185c_traced [DataModel σ] [StackModel σ] (h : Binary.Site installer s 0x185c)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x21d0 (pcAt 0x1861) :=
  ToolsTrace.direct h room 0x21d0 0x1861 0x96f rfl rfl rfl rfl (by decide)

theorem at186d (h : ToolsTrace.Cursor installer origin s 0x186d) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x186f ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x186f
    (xor_r32_r32_effect_step 0x10000186d 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000186d 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem at186f (h : ToolsTrace.Cursor installer origin s 0x186f) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1871 ∧
      gpr t = gpr s ∧
      cond t 4 = ((octet s 1) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1871
    (test_r8_r8_effect_step 0x10000186f 0xc9 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x10000186f 0xc9 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((octet s 1) &&& (octet s 1)) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

theorem at1871 [DataModel σ] (h : ToolsTrace.Cursor installer origin s 0x1871) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 4 then 0x1883 else 0x1873) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x1883 else 0x1873)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001871) (jcc_rel8_effect_step 0x100001871 4 0x10) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001871) (jcc_rel8_effect_exact 0x100001871 4 0x10) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x1883 else pcAt 0x1873) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1060 (h : ToolsTrace.Cursor fullCode origin s 0x1060) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1064 ∧
      gpr t = setReg (gpr s) 6 ((gpr s 10 + (gpr s 8 <<< 0) + 0x0)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1064
    (lea_r64_effect_step 0x100001060 0x4b (by decide) 6 (.sib 10 (some 8) 0 .none) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001060 0x4b (by decide) 6 (.sib 10 (some 8) 0 .none) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1064 (h : ToolsTrace.Cursor fullCode origin s 0x1064) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1067 ∧
      gpr t = setReg (gpr s) 2 (gpr s 9) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1067
    (mov_r64_r64_effect_step 0x100001064 0x4c 0xca (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001064 0x4c 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at1067 (h : ToolsTrace.Cursor fullCode origin s 0x1067) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x106a ∧
      gpr t = setReg (gpr s) 2 (gpr s 2 - gpr s 8) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x106a
    (sub_r64_r64_effect_step 0x100001067 0x4c 0xc2 (by decide) (by decide))
    (sub_r64_r64_effect_exact 0x100001067 0x4c 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem at106a (h : ToolsTrace.Cursor fullCode origin s 0x106a) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x106f ∧
      gpr t = setReg (gpr s) 0 (0x1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x106f
    (mov_r32_imm32_effect_step 0x10000106a 0xb8 (by decide) 0x1)
    (mov_r32_imm32_effect_exact 0x10000106a 0xb8 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at106f (h : ToolsTrace.Cursor fullCode origin s 0x106f) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1072 ∧
      gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1072
    (mov_r64_r64_effect_step 0x10000106f 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000106f 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1074 (h : ToolsTrace.Cursor fullCode origin s 0x1074) :
    ∃ t, ToolsTrace.Cursor fullCode origin t 0x1078 ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 0) == (0xfffffffffffffff5#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1078
    (cmp_r64_imm8_effect_step 0x100001074 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001074 0x48 0xf8 0xf5 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 0) (0xfffffffffffffff5#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at1078 [DataModel σ] (h : ToolsTrace.Cursor fullCode origin s 0x1078) :
    ∃ t, ToolsTrace.Cursor fullCode origin t (if cond s 5 then 0x10d0 else 0x107a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x10d0 else 0x107a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001078) (jcc_rel8_effect_step 0x100001078 5 0x56) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001078) (jcc_rel8_effect_exact 0x100001078 5 0x56) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x10d0 else pcAt 0x107a) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem mkdirResult_traced [DataModel σ] (h : Binary.Site installer s 0x182f) :
    ∃ t, ToolsTrace.Cursor installer s t
      (if !(gpr s 0).msb || gpr s 0 == -17 then 0x1800 else 0x183a) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at182f h.tracked
  obtain ⟨b,pb,eb⟩ := at1832 pa
  rw [f] at pb
  cases bad : (gpr s 0).msb
  · rw [bad] at pb
    exact ⟨b,pb,eb.trans ea⟩
  rw [bad] at pb
  obtain ⟨c,pc,ec,g⟩ := at1834 pb
  obtain ⟨t,pt,et⟩ := at1838 pc
  rw [g,eb,ea] at pt
  exact ⟨t,pt,et.trans (ec.trans (eb.trans ea))⟩

def fileWord (a : Nat) : Nat :=
  (List.range 8).foldr (fun i n => (atOffset (0x1000+a+i)).toNat + 256*n) 0

structure Entry where
  addr : Nat
  path : Harness.Tools.Path
  mode : Nat
  data : Nat
  size : Nat

def manifest : List Entry :=
  [⟨0x317f,⟨[literal "bin",literal "tinycc"]⟩,493,0x47000, 0x68320⟩,
   ⟨0x30e2,⟨[literal "README.md"]⟩,420,0x3440,0x17b⟩,
   ⟨0x30bb,⟨[literal "examples.c"]⟩,420,0x35c0,0x19b⟩,
   ⟨0x31c2,⟨[literal "notes.md"]⟩,420,0x3760,0x310⟩]

def Entry.file (e : Entry) : Harness.Workspace.File :=
  ⟨e.path,e.mode,(List.range e.size).map fun i => atOffset ((if e.data = 0x47000 then 0xe000 else 0x1000 + e.data) + i)⟩

def atTable (e : Entry) (i : Nat) : Bool :=
  let a := 0xc020 + 32*i
  fileWord a == 0x100000000 + e.addr && fileWord (a+8) == e.mode &&
    fileWord (a+16) == 0x100000000 + e.data && fileWord (a+24) == e.size &&
    (List.range (e.path.bytes.length+1)).map (fun j => atOffset (0x1000+e.addr+j)) ==
      e.path.bytes ++ [0] &&
      decide (e.data + e.size ≤ 0xb670 ∨ (e.data = 0x47000 ∧ e.size ≤ 0x68320))

def checkedPath (b : Bytes) := decide (b.length < 256) && b.take 6 == literal "/work/"

def delimiters (b : Bytes) : List Bytes :=
  ((List.range b.length).drop 6).filterMap fun i =>
    if b[i]? = some 47 then some (b.take i) else none

def encodeName (p : Harness.Workspace.Name) : Bytes := p.flatMap fun x => 47 :: x

def components (b : Bytes) : List Bytes :=
  b.foldr (fun d acc => if d == 47 then [] :: acc
    else (d :: acc.headD []) :: acc.tail) [[]]

def directories (p : Harness.Tools.Path) : List Attempt :=
  (delimiters p.bytes).map fun b =>
    ⟨.mkdir ((components b).drop 1) 493,true⟩

section
omit [Bindings]

theorem manifestPinned :
    literalAt 0x310e "/work/" ∧ manifest.length = 4 ∧
      manifest.zipIdx.all (fun x => atTable x.1 x.2) = true := by
  unfold literalAt
  decide +kernel

theorem manifestSafe :
    ∀ e ∈ manifest, checkedPath e.path.bytes = true ∧ UnderWork .writeFile e.path ∧
      directories e.path = Harness.Workspace.parents [literal "work"] e.path.parts ∧
      delimiters e.path.bytes = (if e.addr = 0x317f then [literal "/work/bin"] else []) := by
  simp only [manifest,List.mem_cons,List.not_mem_nil,or_false]
  rintro e (rfl|rfl|rfl|rfl) <;> decide +kernel

def writeLoop : List Nat → Bytes → List Attempt × Bool
  | [], b => if b = [] then ([],true) else ([⟨.write 2 b 0,false⟩],false)
  | n :: ns, b =>
    if b = [] then ([],true)
    else if 0 < n ∧ n ≤ b.length ∧ n ≤ 4096 then
      let r := writeLoop ns (b.drop n)
      (⟨.write 2 b n,true⟩ :: r.1,r.2)
    else ([⟨.write 2 b 0,false⟩],false)

theorem writeLoop_exact (ns : List Nat) (b : Bytes) : writeLoop ns b = Harness.Workspace.writeFull b ns := by
  induction ns generalizing b with
  | nil => simp [writeLoop,Harness.Workspace.writeFull]
  | cons n ns ih =>
    simp [writeLoop,Harness.Workspace.writeFull,Harness.count,Harness.chunkMax,Nat.le_min,ih]

def replacement (p : Harness.Workspace.Name) (m : Nat) (b : Bytes) (c : Choices) : List Attempt :=
  let start : Attempt := ⟨.openFile 2 p ⟨false,true,true,true,false⟩ m,c.opened⟩
  if c.opened then start :: (writeLoop c.chunks b).1 ++ [⟨.close 2,c.closed⟩]
  else [start]

theorem replacement_exact (p : Harness.Workspace.Name) (m : Nat) (b : Bytes) (c : Choices) :
    replacement p m b c = Harness.Workspace.replace p m b c := by
  unfold replacement Harness.Workspace.replace
  rw [writeLoop_exact]
  cases c.opened <;> rfl

def oneFile (f : Harness.Workspace.File) (c : Choices) : List Attempt × Bool :=
  if checkedPath f.path.bytes then
    let p := Harness.Workspace.work f.path
    let written := c.opened && (writeLoop c.chunks f.data).2 && c.closed
    let chmod : List Attempt := if written then [⟨.chmod p f.mode,c.success⟩] else []
    (directories f.path ++ replacement p f.mode f.data c ++ chmod,written && c.success)
  else ([],false)

theorem oneFile_exact (e : Entry) (h : e ∈ manifest) (c : Choices) :
    oneFile e.file c = (Harness.Workspace.install e.file c,Harness.Workspace.installed e.file c) := by
  obtain ⟨ok,_,dirs,_⟩ := manifestSafe e h
  unfold oneFile Harness.Workspace.install Harness.Workspace.installed
  change checkedPath e.file.path.bytes = true at ok
  change directories e.file.path = _ at dirs
  simp only [ok,↓reduceIte,dirs,replacement_exact,writeLoop_exact]
  rfl

def setup (choices : Nat → Choices) : List Request :=
  manifest.zipIdx.flatMap fun x =>
    (oneFile x.1.file (choices x.2)).1.map (Request.setup x.2)

theorem install_files (choices : Nat → Choices) :
    setup choices = Harness.Workspace.startup {files := manifest.map Entry.file, setup := choices} := by
  have go (es : List Entry) (inc : ∀ e ∈ es, e ∈ manifest) (n : Nat) :
      (es.zipIdx n).flatMap (fun x =>
        (oneFile x.1.file (choices x.2)).1.map (Request.setup x.2)) =
      ((es.map Entry.file).zipIdx n).flatMap (fun x =>
        (Harness.Workspace.install x.1 (choices x.2)).map (Request.setup x.2)) := by
    induction es generalizing n with
    | nil => rfl
    | cons e es ih =>
      simp only [List.zipIdx_cons,List.flatMap_cons,List.map_cons,
        oneFile_exact e (inc e List.mem_cons_self),ih (fun k mem => inc k (List.mem_cons_of_mem _ mem))]
  exact go manifest (fun _ h => h) 0

end

theorem loadPath_traced [DataModel σ] (h : Binary.Site installer s 0x1770)
    (r0 : DataReadable s ((gpr s 3 <<< 5) + (0x10000c020#64 <<< 0) + 0) 8) :
    ∃ t, ToolsTrace.Cursor installer s t 0x1785 ∧
      gpr t 7 = memLoad s.external ((gpr s 3 <<< 5) + (0x10000c020#64 <<< 0) + 0) 64 ∧
      gpr t 14 = gpr s 3 <<< 5 ∧
      gpr t 15 = gpr t 7 ∧
      ∀ r ∈ ([3,4,5,12,13] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a0,p0,e0⟩ := at1770 h.tracked
  obtain ⟨a1,p1,e1⟩ := at1773 p0
  obtain ⟨a2,p2,e2⟩ := at1777 p1
  obtain ⟨a3,p3,e3⟩ := at177e p2 (by
    refine DataReadable.of_external_eq ?_ p2.mem
    simp only [e2,e1,e0,setReg]
    exact r0)
  obtain ⟨a4,p4,e4⟩ := at1782 p3
  refine ⟨a4,p4,?_⟩
  simp only [e4,e3,e2,e1,e0,setReg,p2.mem]
  refine ⟨rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem installFileArgs_traced [DataModel σ] (h : Binary.Site installer s 0x1842)
    (r0 : DataReadable s (gpr s 14 + (0x10000c020#64 <<< 0) + 8) 4)
    (r1 : DataReadable s (gpr s 14 + (0x10000c020#64 <<< 0) + 16) 8)
    (r2 : DataReadable s (gpr s 14 + (0x10000c020#64 <<< 0) + 24) 8)
    (r3 : DataReadable s (gpr s 5 + (-56#64)) 8) :
    ∃ t, ToolsTrace.Cursor installer s t 0x185c ∧
      gpr t 7 = memLoad s.external (gpr s 5 + (-56#64)) 64 ∧
      gpr t 6 = (memLoad s.external (gpr s 14 + (0x10000c020#64 <<< 0) + 8) 32).setWidth 64 ∧
      gpr t 2 = memLoad s.external (gpr s 14 + (0x10000c020#64 <<< 0) + 16) 64 ∧
      gpr t 1 = memLoad s.external (gpr s 14 + (0x10000c020#64 <<< 0) + 24) 64 ∧
      ∀ r ∈ ([3,4,5,14] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a0,p0,e0⟩ := at1842 h.tracked
  obtain ⟨a1,p1,e1⟩ := at1849 p0 (by
    refine DataReadable.of_external_eq ?_ p0.mem
    simp only [e0,setReg]
    exact r0)
  obtain ⟨a2,p2,e2⟩ := at184e p1 (by
    refine DataReadable.of_external_eq ?_ p1.mem
    simp only [e1,e0,setReg]
    exact r1)
  obtain ⟨a3,p3,e3⟩ := at1853 p2 (by
    refine DataReadable.of_external_eq ?_ p2.mem
    simp only [e2,e1,e0,setReg]
    exact r2)
  obtain ⟨a4,p4,e4⟩ := at1858 p3 (by
    refine DataReadable.of_external_eq ?_ p3.mem
    simp only [e3,e2,e1,e0,setReg]
    exact r3)
  refine ⟨a4,p4,?_⟩
  simp only [e4,e3,e2,e1,e0,setReg,p0.mem,p1.mem,p2.mem,p3.mem]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> rfl

theorem checkSlash_traced [DataModel σ] (h : Binary.Site installer s 0x1814)
    (read : DataReadable s (gpr s 12 + (gpr s 6 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.Cursor installer s t (if !((memLoad s.external (gpr s 12 + (gpr s 6 <<< 0) + 0x0) 8) == (0x2f#8)) then 0x180c else 0x181b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1814 h.tracked read
  obtain ⟨t,pt,et⟩ := at1819 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem offerRemaining_kept (h : Binary.Site fullCode s 0x1060) :
    ∃ t, ToolsTrace.Cursor fullCode s t 0x1072 ∧
      gpr t 0 = 1 ∧
      gpr t 7 = gpr s 3 ∧
      gpr t 6 = gpr s 10 + (gpr s 8 <<< 0) + 0 ∧
      gpr t 2 = gpr s 9 - gpr s 8 ∧
      ∀ r ∈ ([3,4,5,8,9,10,12,13,14,15] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a0,p0,e0⟩ := at1060 h.tracked
  obtain ⟨a1,p1,e1⟩ := at1064 p0
  obtain ⟨a2,p2,e2⟩ := at1067 p1
  obtain ⟨a3,p3,e3⟩ := at106a p2
  obtain ⟨a4,p4,e4⟩ := at106f p3
  refine ⟨a4,p4,?_⟩
  simp only [e4,e3,e2,e1,e0,setReg]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem writeWouldBlock_traced [DataModel σ] (h : Binary.Site fullCode s 0x1074) :
    ∃ t, ToolsTrace.Cursor fullCode s t (if !((gpr s 0) == (0xfffffffffffffff5#64)) then 0x10d0 else 0x107a) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1074 h.tracked
  obtain ⟨t,pt,et⟩ := at1078 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem compareArgs_traced [DataModel σ] [StackModel σ]
    (h : Binary.Site installer s 0x178a) (small : (gpr s 0).toNat < 256) :
    ∃ t, ToolsTrace.Cursor installer s t 0x17bf ∧
      gpr t 7 = gpr s 15 ∧ gpr t 6 = 0x10000310e ∧ gpr t 2 = 6 ∧
      gpr t 13 = gpr s 0 ∧
      ∀ r ∈ ([3,4,5,12,14,15] : List Reg), gpr t r = gpr s r := by
  obtain ⟨a,pa,ea⟩ := at178a h.tracked
  obtain ⟨b,pb,eb⟩ := at178d pa
  obtain ⟨c,pc,ec,f⟩ := at178f pb
  obtain ⟨d,pd,ed⟩ := at1796 pc
  have n : gpr b 13 = gpr s 0 := by rw [eb,ea]; rfl
  have test : (gpr s 0).toNat ≤ (0xff#64).toNat := Nat.le_of_lt_succ small
  rw [f,n,decide_eq_true test] at pd
  obtain ⟨e,pe,ee⟩ := at17b0 pd
  obtain ⟨g,pg,eg⟩ := at17b5 pe
  obtain ⟨t,pt,et⟩ := at17b8 pg
  refine ⟨t,pt,?_⟩
  rw [et,eg,ee,ed,ec,eb,ea]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem comparePassed_traced [DataModel σ]
    (h : Binary.Site installer s 0x17c4) (ok : dword s 0 = 0) :
    ∃ t, ToolsTrace.Cursor installer s t 0x17cf ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at17c4 h.tracked
  obtain ⟨b,pb,eb⟩ := at17c6 pa
  rw [f,ok,beq_self_eq_true] at pb
  exact ⟨b,pb,eb.trans ea⟩

end JobChannel.HTTPS.Agent.ToolsEffects
