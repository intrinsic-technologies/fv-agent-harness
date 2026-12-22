import Harness.Proofs.HighStrcmpProtectedSpec
import Harness.Proofs.HighAdmitProtectedCompare

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceElf.Ulib
open History.Machine (PrivateCursor PrivatePC privateExec)
open ToolsArgs (LibLayout libSpill CStringAt octetEq)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

private theorem xe1 (h : PrivateCursor strcmpCode origin s 0xe1) :
    ∃ t, PrivateCursor strcmpCode origin t 0xe4 ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xe4
    (mov_r64_r64_effect_step 0x1000000e1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000000e1 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xe4 [DataModel σ] (h : PrivateCursor strcmpCode origin s 0xe4) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor strcmpCode origin t 0xe6 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 7 + 0) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xe6
    (mov_r8_m8_effect_step_data 0x1000000e4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x1000000e4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xe6 (h : PrivateCursor strcmpCode origin s 0xe6) :
    ∃ t, PrivateCursor strcmpCode origin t 0xe8 ∧
      gpr t = gpr s ∧
      cond t 4 = (octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xe8
    (test_r8_r8_effect_step 0x1000000e6 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000000e6 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,f,BitVec.and_self]

private theorem xe8 [DataModel σ] (h : PrivateCursor strcmpCode origin s 0xe8) :
    ∃ t, PrivateCursor strcmpCode origin t (if cond s 4 then 0x104 else 0xea) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 4 then 0x104 else 0xea)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000e8) (jcc_rel8_effect_step 0x1000000e8 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000e8) (jcc_rel8_effect_exact 0x1000000e8 4 0x1a) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x104 else pcAt 0xea) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xea (h : PrivateCursor strcmpCode origin s 0xea) :
    ∃ t, PrivateCursor strcmpCode origin t 0xed ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xed
    (inc_r64_effect_step 0x1000000ea 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000ea 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem xed [DataModel σ] (h : PrivateCursor strcmpCode origin s 0xed) (rd : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, PrivateCursor strcmpCode origin t 0xef ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == memLoad s.external (gpr s 6 + 0) 8) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xef
    (cmp_r8_m8_effect_step_data 0x1000000ed 0 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    (cmp_r8_m8_effect_exact_data 0x1000000ed 0 (by decide) (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (octet s 0) (memLoad s.external (gpr s 6 + 0) 8) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xef [DataModel σ] (h : PrivateCursor strcmpCode origin s 0xef) :
    ∃ t, PrivateCursor strcmpCode origin t (if cond s 5 then 0xff else 0xf1) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 5 then 0xff else 0xf1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000ef) (jcc_rel8_effect_step 0x1000000ef 5 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000ef) (jcc_rel8_effect_exact 0x1000000ef 5 0xe) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xff else pcAt 0xf1) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xf1 (h : PrivateCursor strcmpCode origin s 0xf1) :
    ∃ t, PrivateCursor strcmpCode origin t 0xf4 ∧
      gpr t = setReg (gpr s) 6 (gpr s 6 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xf4
    (inc_r64_effect_step 0x1000000f1 0x48 0xc6 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000f1 0x48 0xc6 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem xf4 [DataModel σ] (h : PrivateCursor strcmpCode origin s 0xf4) (rd : DataReadable s (gpr s 7 + 0) 1) :
    ∃ t, PrivateCursor strcmpCode origin t 0xf6 ∧
      gpr t = setReg (gpr s) 0 (mergeGPR 8 (memLoad s.external (gpr s 7 + 0) 8) (gpr s 0)) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xf6
    (mov_r8_m8_effect_step_data 0x1000000f4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_effect_exact_data 0x1000000f4 0 (by decide) (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xf6 (h : PrivateCursor strcmpCode origin s 0xf6) :
    ∃ t, PrivateCursor strcmpCode origin t 0xf9 ∧
      gpr t = setReg (gpr s) 7 (gpr s 7 + 1) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xf9
    (inc_r64_effect_step 0x1000000f6 0x48 0xc7 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000000f6 0x48 0xc7 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem xf9 (h : PrivateCursor strcmpCode origin s 0xf9) :
    ∃ t, PrivateCursor strcmpCode origin t 0xfb ∧
      gpr t = gpr s ∧
      cond t 5 = !(octet s 0 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xfb
    (test_r8_r8_effect_step 0x1000000f9 0xc0 (by decide) (by decide) (by decide))
    (test_r8_r8_effect_exact 0x1000000f9 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : (CoreTransfer.status t).ZF = ((octet s 0 &&& octet s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,f,BitVec.and_self]

private theorem xfb [DataModel σ] (h : PrivateCursor strcmpCode origin s 0xfb) :
    ∃ t, PrivateCursor strcmpCode origin t (if cond s 5 then 0xed else 0xfd) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 5 then 0xed else 0xfd)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000fb) (jcc_rel8_effect_step 0x1000000fb 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000fb) (jcc_rel8_effect_exact 0x1000000fb 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xed else pcAt 0xfd) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem xfd (h : PrivateCursor strcmpCode origin s 0xfd) :
    ∃ t, PrivateCursor strcmpCode origin t 0xff ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xff
    (xor_r32_r32_effect_step 0x1000000fd 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x1000000fd 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem xff (h : PrivateCursor strcmpCode origin s 0xff) :
    ∃ t, PrivateCursor strcmpCode origin t 0x102 ∧
      gpr t = setReg (gpr s) 0 ((octet s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x102
    (movzx_r32_r8_effect_step 0x1000000ff 0xc0 (by decide) (by decide))
    (movzx_r32_r8_effect_exact 0x1000000ff 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem x102 [DataModel σ] [StackModel σ] (h : PrivateCursor strcmpCode origin s 0x102) :
    ∃ t, PrivateCursor strcmpCode origin t 0x106 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h 0x106
    (jmp_rel8_effect_step_data 0x100000102 0x2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000102 0x2 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem x104 (h : PrivateCursor strcmpCode origin s 0x104) :
    ∃ t, PrivateCursor strcmpCode origin t 0x106 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x106
    (xor_r32_r32_effect_step 0x100000104 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x100000104 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem x106 [DataModel σ] (h : PrivateCursor strcmpCode origin s 0x106) (rd : DataReadable s (gpr s 6 + 0) 1) :
    ∃ t, PrivateCursor strcmpCode origin t 0x109 ∧
      gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 6 + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x109
    (movzx_r32_m8_effect_step_data 0x100000106 1 (.base 6 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x100000106 1 (.base 6 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem x109 (h : PrivateCursor strcmpCode origin s 0x109) :
    ∃ t, PrivateCursor strcmpCode origin t 0x10b ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 - dword s 1).setWidth 64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0x10b
    (sub_r32_r32_effect_step 0x100000109 0xc8 (by decide))
    (sub_r32_r32_effect_exact 0x100000109 0xc8 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

variable [DataModel σ] [StackModel σ]
variable {x : UInt8} {xs ys : Bytes}

private theorem difference (away : PrivatePC (stackTop s))
    (safe : SafeReturn (stackTop s)) (l : LibLayout strcmpCode s)
    (h : ProtectedLibAt strcmpCode s t 0x106 (libSpill s))
    (vx : dword t 0 = word32 x.toNat) (src : CStringAt t (gpr t 6) ys)
    (test : x = ys.headD 0 ↔ xs = ys) : ProtectedCompareResult strcmpCode s xs ys := by
  obtain ⟨b,pb,gb⟩ := x106 (PrivateCursor.start h.toSite) (cByte src).1
  obtain ⟨d,pd,gd⟩ := x109 pb
  have hd := h.scratch pd (by
    intro r n m _ _ _; rw [gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right m])
  have v : dword b 0 = word32 x.toNat := by rw [dword,gb]; exact vx
  have w : dword b 1 = word32 (ys.headD 0).toNat := by rw [dword,gb,(cByte src).2]; exact byte32 _
  obtain ⟨u,hu,cert⟩ := protectedLibLeave away safe hd l.toLibMemory 0x10c rfl rfl rfl rfl rfl
  rw [gd,v,w] at hu
  exact ⟨u,word32 x.toNat - word32 (ys.headD 0).toNat,hu,cert,(subByte ..).trans test⟩

private theorem strcmpFinish (away : PrivatePC (stackTop s))
    (safe : SafeReturn (stackTop s)) (l : LibLayout strcmpCode s) (h : ProtectedLibAt strcmpCode s t 0xff (libSpill s))
    (byte : octet t 0 = x.toBitVec) (src : CStringAt t (gpr t 6) ys)
    (test : x = ys.headD 0 ↔ xs = ys) : ProtectedCompareResult strcmpCode s xs ys := by
  obtain ⟨a,pa,ga⟩ := xff (PrivateCursor.start h.toSite)
  obtain ⟨v,pv,gv⟩ := x102 pa
  have y : CStringAt v (gpr v 6) ys := by rw [gv,ga]; exact cMove src pv.mem
  have hv := h.scratch pv (by intro r n _ _ _ _; rw [gv,ga,setReg,ite_eq_right n])
  exact difference away safe l hv (by rw [dword,gv,ga,byte]; exact byte32 _) y test

private theorem strcmpEmpty (away : PrivatePC (stackTop s))
    (safe : SafeReturn (stackTop s)) (l : LibLayout strcmpCode s)
    (h : ProtectedLibAt strcmpCode s t 0xff (libSpill s))
    (byte : octet t 0 = 0) (src : CStringAt t (gpr t 6) ys) :
    ProtectedCompareResult strcmpCode s [] ys := by
  apply strcmpFinish away safe l h (x := 0) byte src
  cases ys with
  | nil => simp
  | cons y ys =>
    have ne : (0 : UInt8) ≠ y := fun e => src.clean (List.mem_cons.mpr (.inl e))
    simp [ne]

private theorem strcmpLoop (away : PrivatePC (stackTop s))
    (safe : SafeReturn (stackTop s)) (l : LibLayout strcmpCode s)
    (h : ProtectedLibAt strcmpCode s t 0xed (libSpill s)) (byte : octet t 0 = x.toBitVec)
    (nz : x ≠ 0) (left : CStringAt t (gpr t 7) xs) (right : CStringAt t (gpr t 6) ys) :
    ProtectedCompareResult strcmpCode s (x::xs) ys := by
  induction xs generalizing x t ys
  all_goals
    obtain ⟨a,pa,ga,fa⟩ := xed (PrivateCursor.start h.toSite) (cByte right).1
    obtain ⟨b,pb,gb⟩ := xef pa
    rw [fa,byte,(cByte right).2,octetEq] at pb
    by_cases matchByte : x = ys.headD 0
    case neg =>
      rw [decide_eq_false matchByte] at pb
      have hb := h.scratch pb (by intro r _ _ _ _ _; rw [gb,ga])
      apply strcmpFinish away safe l hb (x := x) (by rw [octet,gb,ga]; exact byte)
        (by rw [gb,ga]; exact cMove right pb.mem)
      constructor
      · intro eq; contradiction
      · intro eq; rw [← eq]; rfl
    rw [decide_eq_true matchByte] at pb
    cases ys with
    | nil => exact (nz matchByte).elim
    | cons y ys =>
      rw [List.headD_cons] at matchByte
      subst y
      obtain ⟨d,pd,gd⟩ := xf1 pb
      have lhs := cMove left pd.mem
      have addr : gpr d 7 = gpr t 7 := by rw [gd,gb,ga]; rfl
      rw [← addr] at lhs
      have atLeft := lhs
      obtain ⟨e,pe,ge⟩ := xf4 pd (cByte atLeft).1
      obtain ⟨f,pf,gf⟩ := xf6 pe
      obtain ⟨g,pg,gg,fg⟩ := xf9 pf
      obtain ⟨u,pu,gu⟩ := xfb pg
      have hu := h.scratch pu (by
        intro r a0 _ a6 a7 _
        rw [gu,gg,gf,ge,gd,gb,ga]
        simp only [setReg,ite_eq_right a0,ite_eq_right a6,ite_eq_right a7])
      have rhs : CStringAt u (gpr u 6) ys := by
        rw [gu,gg,gf,ge,gd,gb,ga]; exact cNext right pu.mem
      have loaded : octet f 0 = memLoad d.external (gpr d 7 + 0) 8 := by
        rw [octet,gf,ge]; exact narrow _ _
      have readVal := loaded.trans (cByte atLeft).2
      have next : octet u 0 = octet f 0 := by rw [octet,gu,gg]; rfl
      rw [fg,readVal,byteEq] at hu
      rw [readVal] at next
      simp only [ProtectedCompareResult,List.cons.injEq,true_and]
      first
      | obtain ⟨z,pz,gz⟩ := xfd (PrivateCursor.start hu.toSite)
        have hz := hu.scratch pz (by intro r n _ _ _ _; rw [gz,setReg,ite_eq_right n])
        exact strcmpEmpty away safe l hz (by rw [octet,gz,BitVec.xor_self]; rfl)
          (by rw [gz]; exact cMove rhs pz.mem)
      | rename_i z tail ih
        have clean : z ≠ 0 := fun e => left.clean (List.mem_cons.mpr (.inl e.symm))
        rw [List.headD_cons,decide_eq_false clean] at hu
        have src : CStringAt u (gpr u 7) tail := by
          rw [gu,gg,gf,ge,gd,gb,ga]; exact cNext left pu.mem
        exact ih hu next clean src rhs

end

theorem protectedStrcmpRet : ProtectedStrcmp := by
  intro σ _ _ _ _ _ _ _ _ s xs ys above away safe h l src
  change ProtectedCompareResult strcmpCode s xs ys
  obtain ⟨a,ha,keep⟩ := protectedLibEnterAbove above h l 0xe1 0xe4 (fun p => xe1 p) rfl rfl rfl
  obtain ⟨left,right⟩ := src a ha.mem
  rw [← keep 7 (by decide) (by decide)] at left
  rw [← keep 6 (by decide) (by decide)] at right
  obtain ⟨b,pb,gb⟩ := xe4 (PrivateCursor.start ha.toSite) (cByte left).1
  obtain ⟨d,pd,gd,fd⟩ := xe6 pb
  obtain ⟨e,pe,ge⟩ := xe8 pd
  have byte : octet b 0 = (xs.headD 0).toBitVec := by rw [octet,gb,(cByte left).2]; exact narrow _ _
  rw [fd,byte,byteEq] at pe
  cases xs with
  | nil =>
    have he := ha.scratch pe (by intro r n _ _ _ _; rw [ge,gd,gb,setReg,ite_eq_right n])
    obtain ⟨z,pz,gz⟩ := x104 (PrivateCursor.start he.toSite)
    have hz := he.scratch pz (by intro r n _ _ _ _; rw [gz,setReg,ite_eq_right n])
    apply difference away safe l hz (x := 0) (by rw [dword,gz,BitVec.xor_self]; rfl)
      (by rw [gz,ge,gd,gb]; exact cMove right (pz.mem.trans pe.mem))
    cases ys with
    | nil => simp
    | cons y ys =>
      have ne : (0 : UInt8) ≠ y := fun e => right.clean (List.mem_cons.mpr (.inl e))
      simp [ne]
  | cons x xs =>
    have nz : x ≠ 0 := fun e => left.clean (List.mem_cons.mpr (.inl e.symm))
    rw [List.headD_cons,decide_eq_false nz] at pe
    obtain ⟨f,pf,gf⟩ := xea pe
    have hg := ha.scratch pf (by
      intro r n _ _ q _; rw [gf,ge,gd,gb]; simp only [setReg,ite_eq_right n,ite_eq_right q])
    exact strcmpLoop away safe l hg (by rw [octet,gf,ge,gd]; exact byte) nz
      (by rw [gf,ge,gd,gb]; exact cNext left pf.mem)
      (by rw [gf,ge,gd,gb]; exact cMove right pf.mem)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
