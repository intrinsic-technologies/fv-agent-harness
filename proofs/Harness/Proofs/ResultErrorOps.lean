import Harness.Proofs.ResultErrorCode

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

variable {s t origin : CPU}

theorem push2270 (p : Binary.Site callCode s 0x2270) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.SavedReg s t 0x2271 (gpr s 5) :=
  ToolsTrace.pushReg p room 0x2271 5 1
    (push_r64_effect_step_data 0x100002270 0x55 (by decide))
    (push_r64_effect_exact_data 0x100002270 0x55 (by decide)) rfl rfl rfl

theorem step2271 (h : ToolsTrace.Cursor callCode origin s 0x2271) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x2274 ∧ gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x2274
    (mov_r64_r64_effect_step 0x100002271 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002271 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 5) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

theorem push2274 (p : Binary.Site callCode s 0x2274) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.SavedReg s t 0x2276 (gpr s 14) :=
  ToolsTrace.pushReg p room 0x2276 14 2
    (push_r64_rex_effect_step_data 0x100002274 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x100002274 0x41 0x56 (by decide) (by decide)) rfl rfl rfl

theorem push2276 (p : Binary.Site callCode s 0x2276) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.SavedReg s t 0x2277 (gpr s 3) :=
  ToolsTrace.pushReg p room 0x2277 3 1
    (push_r64_effect_step_data 0x100002276 0x53 (by decide))
    (push_r64_effect_exact_data 0x100002276 0x53 (by decide)) rfl rfl rfl

theorem step2277 (h : ToolsTrace.Cursor callCode origin s 0x2277) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x227a ∧ gpr t = setReg (gpr s) 3 (gpr s 6) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x227a
    (mov_r64_r64_effect_step 0x100002277 0x48 0xf3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002277 0x48 0xf3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 3) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)⟩

theorem step227a (h : ToolsTrace.Cursor callCode origin s 0x227a) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x227d ∧ gpr t = setReg (gpr s) 6 (gpr s 7) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x227d
    (mov_r64_r64_effect_step 0x10000227a 0x48 0xfe (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000227a 0x48 0xfe (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem step227d (h : ToolsTrace.Cursor callCode origin s 0x227d) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x2284 ∧ gpr t = setReg (gpr s) 14 0x10000c000 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x2284
    (lea_r64_effect_step 0x10000227d 0x4c (by decide) 14 (.rip 0x9d7c) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000227d 0x4c (by decide) 14 (.rip 0x9d7c) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 14) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)⟩

theorem step2284 (h : ToolsTrace.Cursor callCode origin s 0x2284) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x2287 ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x2287
    (mov_r64_r64_effect_step 0x100002284 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002284 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem call2287 (p : Binary.Site callCode s 0x2287) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x228c) :=
  ToolsTrace.direct p room 0x1190 0x228c 0xffffef04 rfl rfl rfl rfl (by decide)

theorem step228c (h : ToolsTrace.Cursor callCode origin s 0x228c) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x2293 ∧ gpr t = setReg (gpr s) 6 0x1000032d6 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x2293
    (lea_r64_effect_step 0x10000228c 0x48 (by decide) 6 (.rip 0x1043) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000228c 0x48 (by decide) 6 (.rip 0x1043) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem step2293 (h : ToolsTrace.Cursor callCode origin s 0x2293) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x2296 ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x2296
    (mov_r64_r64_effect_step 0x100002293 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100002293 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem call2296 (p : Binary.Site callCode s 0x2296) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x229b) :=
  ToolsTrace.direct p room 0x1190 0x229b 0xffffeef5 rfl rfl rfl rfl (by decide)

theorem step229b (h : ToolsTrace.Cursor callCode origin s 0x229b) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22a2 ∧ gpr t = setReg (gpr s) 6 0x10002c0d0 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22a2
    (lea_r64_effect_step 0x10000229b 0x48 (by decide) 6 (.rip 0x29e2e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000229b 0x48 (by decide) 6 (.rip 0x29e2e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem step22a2 (h : ToolsTrace.Cursor callCode origin s 0x22a2) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22a5 ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22a5
    (mov_r64_r64_effect_step 0x1000022a2 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022a2 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem call22a5 (p : Binary.Site callCode s 0x22a5) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x22aa) :=
  ToolsTrace.direct p room 0x1190 0x22aa 0xffffeee6 rfl rfl rfl rfl (by decide)

theorem step22aa (h : ToolsTrace.Cursor callCode origin s 0x22aa) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22b1 ∧ gpr t = setReg (gpr s) 6 0x1000032f4 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22b1
    (lea_r64_effect_step 0x1000022aa 0x48 (by decide) 6 (.rip 0x1043) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000022aa 0x48 (by decide) 6 (.rip 0x1043) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem step22b1 (h : ToolsTrace.Cursor callCode origin s 0x22b1) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22b4 ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22b4
    (mov_r64_r64_effect_step 0x1000022b1 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022b1 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem call22b4 (p : Binary.Site callCode s 0x22b4) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x22b9) :=
  ToolsTrace.direct p room 0x1190 0x22b9 0xffffeed7 rfl rfl rfl rfl (by decide)

theorem step22b9 (h : ToolsTrace.Cursor callCode origin s 0x22b9) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22bc ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22bc
    (mov_r64_r64_effect_step 0x1000022b9 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022b9 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem step22bc (h : ToolsTrace.Cursor callCode origin s 0x22bc) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22bf ∧ gpr t = setReg (gpr s) 6 (gpr s 3) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22bf
    (mov_r64_r64_effect_step 0x1000022bc 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022bc 0x48 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem call22bf (p : Binary.Site callCode s 0x22bf) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1330 (pcAt 0x22c4) :=
  ToolsTrace.direct p room 0x1330 0x22c4 0xfffff06c rfl rfl rfl rfl (by decide)

theorem step22c4 (h : ToolsTrace.Cursor callCode origin s 0x22c4) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22c7 ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22c7
    (mov_r64_r64_effect_step 0x1000022c4 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022c4 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem step22c7 (h : ToolsTrace.Cursor callCode origin s 0x22c7) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22cc ∧ gpr t = setReg (gpr s) 6 0x20 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22cc
    (mov_r32_imm32_effect_step 0x1000022c7 0xbe (by decide) 0x20)
    (mov_r32_imm32_effect_exact 0x1000022c7 0xbe (by decide) 0x20)
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem call22cc (p : Binary.Site callCode s 0x22cc) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1210 (pcAt 0x22d1) :=
  ToolsTrace.direct p room 0x1210 0x22d1 0xffffef3f rfl rfl rfl rfl (by decide)

theorem step22d1 (h : ToolsTrace.Cursor callCode origin s 0x22d1) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22d4 ∧ gpr t = setReg (gpr s) 7 (gpr s 3) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22d4
    (mov_r64_r64_effect_step 0x1000022d1 0x48 0xdf (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022d1 0x48 0xdf (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem call22d4 (p : Binary.Site callCode s 0x22d4) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x15b0 (pcAt 0x22d9) :=
  ToolsTrace.direct p room 0x15b0 0x22d9 0xfffff2d7 rfl rfl rfl rfl (by decide)

theorem step22d9 (h : ToolsTrace.Cursor callCode origin s 0x22d9) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22dc ∧ gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22dc
    (mov_r64_r64_effect_step 0x1000022d9 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022d9 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem step22dc (h : ToolsTrace.Cursor callCode origin s 0x22dc) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22df ∧ gpr t = setReg (gpr s) 6 (gpr s 0) := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22df
    (mov_r64_r64_effect_step 0x1000022dc 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000022dc 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem call22df (p : Binary.Site callCode s 0x22df) (room : DataWritable s (pushAddr s) 8) :
    ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x22e4) :=
  ToolsTrace.direct p room 0x1190 0x22e4 0xffffeeac rfl rfl rfl rfl (by decide)

theorem step22f6 (h : ToolsTrace.Cursor callCode origin s 0x22f6) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x22fd ∧ gpr t = setReg (gpr s) 6 0x100003140 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x22fd
    (lea_r64_effect_step 0x1000022f6 0x48 (by decide) 6 (.rip 0xe43) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000022f6 0x48 (by decide) 6 (.rip 0xe43) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem step22fd (h : ToolsTrace.Cursor callCode origin s 0x22fd) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x230f ∧ gpr t = gpr s := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x230f
    (jmp_rel8_effect_step_data 0x1000022fd 0x10 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x1000022fd 0x10 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,funext fun x => e.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step22ff (h : ToolsTrace.Cursor callCode origin s 0x22ff) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x2306 ∧ gpr t = setReg (gpr s) 6 0x10000326b := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x2306
    (lea_r64_effect_step 0x1000022ff 0x48 (by decide) 6 (.rip 0xf65) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000022ff 0x48 (by decide) 6 (.rip 0xf65) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem step2306 (h : ToolsTrace.Cursor callCode origin s 0x2306) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x230f ∧ gpr t = gpr s := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x230f
    (jmp_rel8_effect_step_data 0x100002306 0x7 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100002306 0x7 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,funext fun x => e.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem step2308 (h : ToolsTrace.Cursor callCode origin s 0x2308) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x230f ∧ gpr t = setReg (gpr s) 6 0x1000031d1 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x230f
    (lea_r64_effect_step 0x100002308 0x48 (by decide) 6 (.rip 0xec2) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002308 0x48 (by decide) 6 (.rip 0xec2) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 6) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

theorem step230f (h : ToolsTrace.Cursor callCode origin s 0x230f) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x2316 ∧ gpr t = setReg (gpr s) 7 0x10000c000 := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x2316
    (lea_r64_effect_step 0x10000230f 0x48 (by decide) 7 (.rip 0x9cea) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000230f 0x48 (by decide) 7 (.rip 0x9cea) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,written (t := t) (s := s) (d := 7) e.writes (fun x ne =>
    e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

theorem pop2316 (p : Binary.Site callCode s 0x2316) (room : DataReadable s (stackPtr s) 8) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt 0x2317 ∧ ToolsTrace.Restored s t 3 (stackTop s) :=
  ToolsTrace.popReg p room 0x2317 3 1
    (pop_r64_effect_step_data 0x100002316 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002316 0x5b (by decide)) rfl rfl rfl

theorem pop2317 (p : Binary.Site callCode s 0x2317) (room : DataReadable s (stackPtr s) 8) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt 0x2319 ∧ ToolsTrace.Restored s t 14 (stackTop s) :=
  ToolsTrace.popReg p room 0x2319 14 2
    (pop_r64_rex_effect_step_data 0x100002317 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002317 0x41 0x5e (by decide) (by decide)) rfl rfl rfl

theorem pop2319 (p : Binary.Site callCode s 0x2319) (room : DataReadable s (stackPtr s) 8) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt 0x231a ∧ ToolsTrace.Restored s t 5 (stackTop s) :=
  ToolsTrace.popReg p room 0x231a 5 1
    (pop_r64_effect_step_data 0x100002319 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002319 0x5d (by decide)) rfl rfl rfl

theorem step231a (h : ToolsTrace.Cursor callCode origin s 0x231a) :
    ∃ t, ToolsTrace.Cursor callCode origin t 0x1190 ∧ gpr t = gpr s := by
  obtain ⟨t,pt,e⟩ := ToolsTrace.exec h 0x1190
    (jmp_rel32_effect_step_data 0x10000231a 0xffffee71 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x10000231a 0xffffee71 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,pt,funext fun x => e.agrees.agree (.reg x) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem pop231f (p : Binary.Site callCode s 0x231f) (room : DataReadable s (stackPtr s) 8) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt 0x2320 ∧ ToolsTrace.Restored s t 3 (stackTop s) :=
  ToolsTrace.popReg p room 0x2320 3 1
    (pop_r64_effect_step_data 0x10000231f 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000231f 0x5b (by decide)) rfl rfl rfl

theorem pop2320 (p : Binary.Site callCode s 0x2320) (room : DataReadable s (stackPtr s) 8) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt 0x2322 ∧ ToolsTrace.Restored s t 14 (stackTop s) :=
  ToolsTrace.popReg p room 0x2322 14 2
    (pop_r64_rex_effect_step_data 0x100002320 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002320 0x41 0x5e (by decide) (by decide)) rfl rfl rfl

theorem pop2322 (p : Binary.Site callCode s 0x2322) (room : DataReadable s (stackPtr s) 8) :
    ∃ t, ReadyToStep t ∧ t.RIP = pcAt 0x2323 ∧ ToolsTrace.Restored s t 5 (stackTop s) :=
  ToolsTrace.popReg p room 0x2323 5 1
    (pop_r64_effect_step_data 0x100002322 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002322 0x5d (by decide)) rfl rfl rfl

theorem ret2323 (p : Binary.Site callCode s 0x2323) (read : DataReadable s (stackPtr s) 8)
    (low : (stackTop s).toNat < memoryLimit Mem) :
    ∃ t, ToolsTrace.Retired s t := ToolsTrace.ret p read low rfl rfl

end JobChannel.HTTPS.Agent.ProcessResults.Err
