import Harness.Proofs.ProcessResultsRunAppend
import Harness.Proofs.ProcessResultsRunPid
import Harness.Proofs.ProcessResultsRunErrors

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

private theorem at2065 (h : ToolsTrace.Cursor body2000 origin s 0x2065) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2068 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2068
    (xor_r32_r32_rex_effect_step 0x100002065 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002065 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem at2068 (h : ToolsTrace.Cursor body2000 origin s 0x2068)
    (read : DataReadable s (gpr s 5 + (-0x80#64)) 2) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x206d ∧
      gpr t = gpr s ∧
      cond t 4 = ((memLoad s.external (gpr s 5 + (-0x80#64)) 16) == (0x0#16)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x206d
    (cmp_m16_imm8_effect_step_data 0x100002068 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m16_imm8_effect_exact_data 0x100002068 (.base 5 (.d8 0x80)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 5 + (-0x80#64)) 16) (0x0#16) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF]

private theorem at206d (h : ToolsTrace.Cursor body2000 origin s 0x206d) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2071 ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 (if cond s 4 then 1 else 0) (gpr s 15)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2071
    (X86Proofs.Lift.StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x10000206d 4 0x41 (by decide) 0xc7 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x10000206d 4 0x41 (by decide) 0xc7 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem at2071 (h : ToolsTrace.Cursor body2000 origin s 0x2071) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2085 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2085
    (jmp_rel8_effect_step_data 0x100002071 0x12 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100002071 0x12 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem complete (p : Printing check s origin t v out xs 0x2065)
    (pos : 0 < xs.length) :
    ∃ u, Steps check origin u ∧ Output s u (decide (v % 65536 = 0),xs) := by
  obtain ⟨b,pb,eb⟩ := at2065 (p.site body2000Found).tracked
  obtain ⟨c,pc,ec,flag⟩ := at2068 pb (by
    refine DataReadable.of_external_eq ?_ pb.mem
    rw [eb]; exact p.readStatus (by decide))
  obtain ⟨d,pd,ed⟩ := at206d pc
  obtain ⟨u,pu,eu⟩ := at2071 pd
  have q := p.step pu (by change gpr u 4 = _; rw [eu,ed,ec,eb]; rfl)
    (by rw [eu,ed,ec,eb]; rfl) (by rw [eu,ed,ec,eb]; rfl)
  refine ⟨u,q.route,⟨q.saved,pu.toSite,.fit q.buf pos,?_⟩⟩
  have zero : gpr c 15 = 0 := by rw [ec,eb,BitVec.xor_self]; rfl
  have frame : gpr b 5 = gpr t 5 := by rw [eb]; rfl
  rw [dword,eu,ed,flag,zero,frame,pb.mem]
  simp only [beq_iff_eq]
  have success : memLoad t.external (gpr t 5 + (-128#64)) 16 = 0#16 ↔ v % 65536 = 0 :=
    statusZero p.small p.load
  by_cases good : v % 65536 = 0
  · rw [ite_eq_left (success.mpr good),decide_eq_true good] <;> rfl
  · rw [ite_eq_right (mt success.mp good),decide_eq_false good] <;> rfl

theorem reportSteps (signed : Signing check)
    (signedLength : ∀ w : Word, (literal (toString w.toInt)).length ≤ 20)
    {f a s t child status} {out : Bytes} (entry : Entry s f a) (parent : Parent a s t 0x1d3e)
    (pid : (gpr t 14).toInt = Int.ofNat child) (small : status < 2^32)
    (load : memLoad t.external (gpr t 5 + (-128#64)) 32 = BitVec.ofNat 32 status)
    (count : (gpr t 3).toNat = out.length) (bound : out.length ≤ ResultIO.captureLimit)
    (data : Resident t.external 0x100042350 out) :
    ∃ u, Steps check t u ∧ Output s u (ResultIO.formatted a (.child child status out)) := by
  obtain ⟨b,p,size⟩ := printPid signed signedLength entry parent pid small load count bound data
  obtain ⟨c,q⟩ := appendReport signed signedLength p size
  refine complete q ?_
  rw [reportBytes]
  simp only [List.length_append,show (literal "[pid ").length = 5 by rfl]
  omega

theorem report (signed : SignedDecimal)
    (signedLength : ∀ w : Word, (literal (toString w.toInt)).length ≤ 20) : Report := by
  intro f a s t child status out entry parent pid small load count bound data
  obtain ⟨u,path,output⟩ := reportSteps (signing signed) signedLength entry parent pid small
    load count bound data
  exact ⟨u,path.route,output⟩

theorem command {r : KernelRun} {k n : Nat}
    (start : Start r k n) (collect : Collect r k n) (capture : Capture.Contract r k n)
    (errors : ErrorCall) (signed : SignedDecimal)
    (signedLength : ∀ w : Word, (literal (toString w.toInt)).length ≤ 20) :
    Command r k n .run :=
  assemble start collect capture (failures errors) (report signed signedLength)

end JobChannel.HTTPS.Agent.ProcessResults.Run
