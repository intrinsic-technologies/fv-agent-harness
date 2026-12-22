import Harness.Proofs.ProcessResultsRunPrinting
import Harness.Proofs.ProcessResultsRunStatus

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure
open ResultIO (Event Row)
open ToolsEffects (body1c35 body1c35Found body1e7f body1e7fFound body2000 body2000Found)
variable {check : Prop} {s t u origin : CPU} {a : Tools.Action} {f : Frame}

variable {v child : Nat} {out xs : Bytes}

private theorem at1d5f (h : ToolsTrace.Cursor body1c35 origin s 0x1d5f)
    (read : DataReadable s (gpr s 5 + (-0x80#64)) 1) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d63 ∧
      gpr t = gpr s ∧
      cond t 4 = (((memLoad s.external (gpr s 5 + (-0x80#64)) 8) &&& 0x7f) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d63
    (test_m8_imm8_effect_step_data 0x100001d5f (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x7f)
    (test_m8_imm8_effect_exact_data 0x100001d5f (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x7f)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((memLoad s.external (gpr s 5 + (-0x80#64)) 8) &&& 0x7f) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z]

private theorem at1d63 (h : ToolsTrace.Cursor body1c35 origin s 0x1d63) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 4 then 0x201c else 0x1d69) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x201c else 0x1d69)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001d63) (jcc_rel32_effect_step 0x100001d63 4 0x2b3) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001d63) (jcc_rel32_effect_exact 0x100001d63 4 0x2b3) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x201c else pcAt 0x1d69) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1d69 (h : ToolsTrace.Cursor body1c35 origin s 0x1d69) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d70 ∧
      gpr t = setReg (gpr s) 7 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d70
    (lea_r64_effect_step 0x100001d69 0x48 (by decide) 7 (.rip 0xa290) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d69 0x48 (by decide) 7 (.rip 0xa290) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1d70 (h : ToolsTrace.Cursor body1c35 origin s 0x1d70) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d77 ∧
      gpr t = setReg (gpr s) 6 (0x100003045) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d77
    (lea_r64_effect_step 0x100001d70 0x48 (by decide) 6 (.rip 0x12ce) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d70 0x48 (by decide) 6 (.rip 0x12ce) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem call1d77 (h : Binary.Site body1c35 s 0x1d77)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x1d7c) :=
  ToolsTrace.direct h room 0x1190 0x1d7c 0xfffff414 rfl rfl rfl rfl (by decide)

private theorem at1d7c (h : ToolsTrace.Cursor body1c35 origin s 0x1d7c)
    (read : DataReadable s (gpr s 5 + (-0x80#64)) 4) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d7f ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-0x80#64)) 32).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d7f
    (mov_r32_m32_low_effect_step_data 0x100001d7c 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    (mov_r32_m32_low_effect_exact_data 0x100001d7c 0 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1d7f (h : ToolsTrace.Cursor body1c35 origin s 0x1d7f) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d82 ∧
      gpr t = setReg (gpr s) 0 ((dword s 0 &&& 127).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d82
    (and_r32_imm8_effect_step 0x100001d7f 0xe0 0x7f (by decide) (by decide))
    (and_r32_imm8_effect_exact 0x100001d7f 0xe0 0x7f (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem at1d82 (h : ToolsTrace.Cursor body1c35 origin s 0x1d82) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x2033 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2033
    (jmp_rel32_effect_step_data 0x100001d82 0x2ac (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001d82 0x2ac (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at201c (h : ToolsTrace.Cursor body2000 origin s 0x201c) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2023 ∧
      gpr t = setReg (gpr s) 7 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2023
    (lea_r64_effect_step 0x10000201c 0x48 (by decide) 7 (.rip 0x9fdd) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x10000201c 0x48 (by decide) 7 (.rip 0x9fdd) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at2023 (h : ToolsTrace.Cursor body2000 origin s 0x2023) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x202a ∧
      gpr t = setReg (gpr s) 6 (0x100003288) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x202a
    (lea_r64_effect_step 0x100002023 0x48 (by decide) 6 (.rip 0x125e) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002023 0x48 (by decide) 6 (.rip 0x125e) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem call202a (h : Binary.Site body2000 s 0x202a)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x202f) :=
  ToolsTrace.direct h room 0x1190 0x202f 0xfffff161 rfl rfl rfl rfl (by decide)

private theorem at202f (h : ToolsTrace.Cursor body2000 origin s 0x202f)
    (read : DataReadable s (gpr s 5 + (-0x7f#64)) 1) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2033 ∧
      gpr t = setReg (gpr s) 0 ((memLoad s.external (gpr s 5 + (-0x7f#64)) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2033
    (movzx_r32_m8_effect_step_data 0x10000202f 0 (.base 5 (.d8 0x81)) (by decide) (by decide) (by decide))
    (movzx_r32_m8_effect_exact_data 0x10000202f 0 (.base 5 (.d8 0x81)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem Printing.readStatus {pc n : Nat} (p : Printing check s origin t v out xs pc) (le : n ≤ 4) :
    DataReadable t (gpr t 5 + (-128#64)) n := by
  have stack := p.stack
  unfold StackRoom at stack
  apply p.buf.image.read
  exact .inr (by rw [p.addr]; omega)

private theorem printSignal (p : Printing check s origin t v out xs 0x1d69) (size : xs.length ≤ 25) :
    ∃ u, Printing check s origin u v out (xs ++ literal " killed by signal ") 0x2033 ∧
      (dword u 0).toNat = v % 128 := by
  obtain ⟨b,pb,eb⟩ := at1d69 (p.site body1c35Found).tracked
  obtain ⟨c,pc,ec⟩ := at1d70 pb
  have q := p.step pc (by change gpr c 4 = _; rw [ec,eb]; rfl)
    (by rw [ec,eb]; rfl) (by rw [ec,eb]; rfl)
  obtain ⟨pushed,call⟩ := call1d77 pc.toSite (pushRoom q.buf.image q.room)
  obtain ⟨d,next,_,_⟩ := q.message .killed (by rw [ec,eb]; rfl) (by rw [ec]; rfl)
    (by omega) (Nat.le_trans (Nat.add_le_add_right size 18) (by decide)) call (by decide)
  obtain ⟨e,pe,ee⟩ := at1d7c (next.site body1c35Found).tracked (next.readStatus (by decide))
  obtain ⟨g,pg,eg⟩ := at1d7f pe
  obtain ⟨u,pu,eu⟩ := at1d82 pg
  refine ⟨u,next.step pu (by change gpr u 4 = _; rw [eu,eg,ee]; rfl)
    (by rw [eu,eg,ee]; rfl) (by rw [eu,eg,ee]; rfl),?_⟩
  rw [dword,eu,eg,dword,ee]
  change (((((memLoad d.external (gpr d 5 + (-128#64)) 32).setWidth 64).setWidth 32
    &&& 127).setWidth 64).setWidth 32).toNat = _
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  exact signalValue next.small next.load

private theorem printExit (p : Printing check s origin t v out xs 0x201c) (size : xs.length ≤ 25) :
    ∃ u, Printing check s origin u v out (xs ++ literal " exited with status ") 0x2033 ∧
      (dword u 0).toNat = v / 256 % 256 := by
  obtain ⟨b,pb,eb⟩ := at201c (p.site body2000Found).tracked
  obtain ⟨c,pc,ec⟩ := at2023 pb
  have q := p.step pc (by change gpr c 4 = _; rw [ec,eb]; rfl)
    (by rw [ec,eb]; rfl) (by rw [ec,eb]; rfl)
  obtain ⟨pushed,call⟩ := call202a pc.toSite (pushRoom q.buf.image q.room)
  obtain ⟨d,next,_,_⟩ := q.message .exited (by rw [ec,eb]; rfl) (by rw [ec]; rfl)
    (by omega) (Nat.le_trans (Nat.add_le_add_right size 20) (by decide)) call (by decide)
  have step : gpr d 5 + (-127#64) = gpr d 5 + (-128#64) + 1 := by
    rw [BitVec.add_assoc]; rfl
  have stack := next.stack
  unfold StackRoom at stack
  have read : DataReadable d (gpr d 5 + (-127#64)) 1 := by
    rw [step]
    apply next.buf.image.read
    refine .inr ?_
    have addr := next.addr
    have nextByte : (gpr d 5 + (-128#64) + 1).toNat = (stackPtr d).toNat + 64 + 1 := by
      exact (bump_nat (gpr d 5 + (-128#64)) 1 (by omega)).trans (congrArg (· + 1) addr)
    rw [nextByte]
    omega
  obtain ⟨u,pu,eu⟩ := at202f (next.site body2000Found).tracked read
  refine ⟨u,next.step pu (by change gpr u 4 = _; rw [eu]; rfl)
    (by rw [eu]; rfl) (by rw [eu]; rfl),?_⟩
  rw [dword,eu]
  change (((memLoad d.external (gpr d 5 + (-127#64)) 8).setWidth 64).setWidth 32).toNat = _
  rw [step,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.toNat_setWidth_of_le (by decide)]
  exact exitByte next.small next.load

theorem printReason (p : Printing check s origin t v out xs 0x1d5f) (size : xs.length ≤ 25) :
    ∃ u, Printing check s origin u v out (xs ++ reason v) 0x2033 ∧
      (dword u 0).toNat = number v ∧ (xs ++ reason v).length ≤ 45 := by
  obtain ⟨b,pb,eb,flag⟩ := at1d5f (p.site body1c35Found).tracked (p.readStatus (by decide))
  obtain ⟨c,pc,ec⟩ := at1d63 pb
  simp only [flag,beq_iff_eq,signalTest p.small p.load] at pc
  have regs := ec.trans eb
  have q := p.step pc (congrFun regs 4) (congrFun regs 5) (congrFun regs 3)
  by_cases hit : v % 128 = 0
  · rw [ite_eq_left hit] at q
    obtain ⟨u,h,num⟩ := printExit q size
    rw [reason,number,ite_eq_left hit,ite_eq_left hit]
    refine ⟨u,h,num,?_⟩
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add_right size 20) (by decide)
  · rw [ite_eq_right hit] at q
    obtain ⟨u,h,num⟩ := printSignal q size
    rw [reason,number,ite_eq_right hit,ite_eq_right hit]
    refine ⟨u,h,num,?_⟩
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add_right size 18) (by decide)

end JobChannel.HTTPS.Agent.ProcessResults.Run
