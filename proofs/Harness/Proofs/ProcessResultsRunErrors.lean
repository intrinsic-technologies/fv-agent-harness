import Harness.Proofs.ProcessResultsRunSteps
import Harness.Proofs.ProcessResultsRunFrame
import Harness.Proofs.ProcessResultsRunAssemble
import Harness.Proofs.ProcessResultsDeny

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
private theorem at1c48 (h : ToolsTrace.Cursor body1c35 origin s 0x1c48) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1c4b ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1c4b
    (test_r64_r64_effect_step 0x100001c48 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001c48 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at1c4b (h : ToolsTrace.Cursor body1c35 origin s 0x1c4b) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t (if cond s 8 then 0x1f1d else 0x1c51) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1f1d else 0x1c51)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001c4b) (jcc_rel32_effect_step 0x100001c4b 8 0x2cc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001c4b) (jcc_rel32_effect_exact 0x100001c4b 8 0x2cc) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1f1d else pcAt 0x1c51) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1f1d (h : ToolsTrace.Cursor body1e7f origin s 0x1f1d) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1f24 ∧
      gpr t = setReg (gpr s) 7 (0x10000309b) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f24
    (lea_r64_effect_step 0x100001f1d 0x48 (by decide) 7 (.rip 0x1177) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f1d 0x48 (by decide) 7 (.rip 0x1177) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1f24 (h : ToolsTrace.Cursor body1e7f origin s 0x1f24) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1f27 ∧
      gpr t = setReg (gpr s) 6 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f27
    (mov_r64_r64_effect_step 0x100001f24 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001f24 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1f2c (h : ToolsTrace.Cursor body1e7f origin s 0x1f2c) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x2085 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2085
    (jmp_rel32_effect_step_data 0x100001f2c 0x154 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001f2c 0x154 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at1ff4 (h : ToolsTrace.Cursor body1e7f origin s 0x1ff4) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ffb ∧
      gpr t = setReg (gpr s) 7 (0x1000032e3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ffb
    (lea_r64_effect_step 0x100001ff4 0x48 (by decide) 7 (.rip 0x12e8) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001ff4 0x48 (by decide) 7 (.rip 0x12e8) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1ffb (h : ToolsTrace.Cursor body1e7f origin s 0x1ffb) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ffe ∧
      gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ffe
    (mov_r64_r64_effect_step 0x100001ffb 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ffb 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1ffe (h : ToolsTrace.Cursor body1e7f origin s 0x1ffe) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x207d ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x207d
    (jmp_rel8_effect_step_data 0x100001ffe 0x7d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100001ffe 0x7d (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at2000 (h : ToolsTrace.Cursor body2000 origin s 0x2000) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2007 ∧
      gpr t = setReg (gpr s) 7 (0x10000319f) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2007
    (lea_r64_effect_step 0x100002000 0x48 (by decide) 7 (.rip 0x1198) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002000 0x48 (by decide) 7 (.rip 0x1198) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at2007 (h : ToolsTrace.Cursor body2000 origin s 0x2007) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x207a ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x207a
    (jmp_rel8_effect_step_data 0x100002007 0x71 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100002007 0x71 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at207a (h : ToolsTrace.Cursor body2000 origin s 0x207a) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x207d ∧
      gpr t = setReg (gpr s) 6 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x207d
    (mov_r64_r64_effect_step 0x10000207a 0x48 0xc6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000207a 0x48 0xc6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem commonError (errors : Diagnostics check) (entry : Entry s f a)
    (p : Parent a s t 0x207d) {name : String} {v : Int}
    (tag : Message (gpr t 7) (literal name)) (code : (gpr t 6).toInt = v) :
    ∃ u, Steps check t u ∧ Output s u (false, ResultIO.failure name a.first.bytes v) := by
  have site : Binary.Site body2000 t 0x207d :=
    ⟨p.ready,p.ip,wide,p.buf.image.code body2000Found⟩
  have space := room entry p.sp
  obtain ⟨b,call⟩ := ToolsTrace.direct site (pushRoom p.buf.image space)
    0x2270 0x2082 0x1ee rfl rfl rfl rfl (by decide)
  obtain ⟨path,len⟩ := p.first entry
  obtain ⟨c,out,guard⟩ := errors call (by decide) space
    (by rw [p.sp]; exact Nat.le_trans (by decide) entry.low) (.fit p.buf) tag rfl path len
  rw [code,List.nil_append] at out
  obtain ⟨u,final,regs⟩ := failureStatus ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body2000Found⟩
  have sp : stackPtr c = stackPtr t := out.keep 4 (by decide)
  have saved := saveAcross entry.space p.toSavedSlots sp out.frame
  have last : stackPtr u = stackPtr c := by change gpr u 4 = _; rw [regs]; rfl
  have path : Steps check t c :=
    ⟨out.route,fun on => .cons (offAt p.ip (by decide)) call.trace (guard on)⟩
  refine ⟨u,path.join (.late final.route),⟨saved.trans (.same last final.mem),final.toSite,
    out.buf.same final.mem,?_⟩⟩
  rw [dword,regs]; rfl

theorem forkError (errors : Diagnostics check) (entry : Entry s f a)
    (p : Parent a s t 0x1ff4) {v : Int} (code : (gpr t 14).toInt = v) :
    ∃ u, Steps check t u ∧ Output s u (ResultIO.formatted a (.failed .fork v)) := by
  have site : Binary.Site body1e7f t 0x1ff4 := ⟨p.ready,p.ip,wide,p.buf.image.code body1e7fFound⟩
  obtain ⟨b,pb,eb⟩ := at1ff4 site.tracked
  obtain ⟨c,pc,ec⟩ := at1ffb pb
  obtain ⟨d,pd,ed⟩ := at1ffe pc
  have parent := p.changeSite pd.ready pd.rip pd.mem
    (by change gpr d 4 = _; rw [ed,ec,eb]; rfl) (by rw [ed,ec,eb]; rfl)
  obtain ⟨u,route,out⟩ := commonError (name := "fork") (v := v) errors entry parent
    (by rw [ed,ec,eb]; exact Message.namefork) (by rw [ed,ec,eb]; exact code)
  exact ⟨u,(Steps.late (check := check) pd.route).join route,out⟩

theorem waitError (errors : Diagnostics check) (entry : Entry s f a)
    (p : Parent a s t 0x2000) {v : Int} (code : (gpr t 0).toInt = v) :
    ∃ u, Steps check t u ∧ Output s u (ResultIO.formatted a (.failed .wait v)) := by
  have site : Binary.Site body2000 t 0x2000 := ⟨p.ready,p.ip,wide,p.buf.image.code body2000Found⟩
  obtain ⟨b,pb,eb⟩ := at2000 site.tracked
  obtain ⟨c,pc,ec⟩ := at2007 pb
  obtain ⟨d,pd,ed⟩ := at207a pc
  have parent := p.changeSite pd.ready pd.rip pd.mem
    (by change gpr d 4 = _; rw [ed,ec,eb]; rfl) (by rw [ed,ec,eb]; rfl)
  obtain ⟨u,route,out⟩ := commonError (name := "wait4") (v := v) errors entry parent
    (by rw [ed,ec,eb]; exact Message.namewait4) (by rw [ed,ec,eb]; exact code)
  exact ⟨u,(Steps.late (check := check) pd.route).join route,out⟩

theorem pipeError (errors : Diagnostics check) (entry : Entry s f a)
    (p : Parent a s t 0x1c48) {v : Int} (code : (gpr t 0).toInt = v)
    (bad : v < 0) (zero : gpr t 15 = 0) :
    ∃ u, Steps check t u ∧ Output s u (ResultIO.formatted a (.failed .pipe v)) := by
  have site : Binary.Site body1c35 t 0x1c48 := ⟨p.ready,p.ip,wide,p.buf.image.code body1c35Found⟩
  obtain ⟨b,pb,eb,flag⟩ := at1c48 site.tracked
  obtain ⟨c,pc,ec⟩ := at1c4b pb
  have neg : (gpr t 0).msb = true := by rw [BitVec.msb_eq_toInt,code]; exact decide_eq_true bad
  rw [flag,ite_eq_left neg] at pc
  have q := p.after pc (ec.trans eb)
  have go : Binary.Site body1e7f c 0x1f1d := ⟨q.ready,q.ip,wide,q.buf.image.code body1e7fFound⟩
  obtain ⟨d,pd,ed⟩ := at1f1d go.tracked
  obtain ⟨e,pe,ee⟩ := at1f24 pd
  have parent := q.changeSite pe.ready pe.rip pe.mem
    (by change gpr e 4 = _; rw [ee,ed]; rfl) (by rw [ee,ed]; rfl)
  have space := room entry parent.sp
  obtain ⟨x,call⟩ := ToolsTrace.direct pe.toSite (pushRoom parent.buf.image space)
    0x2270 0x1f2c 0x344 rfl rfl rfl rfl (by decide)
  obtain ⟨path,len⟩ := parent.first entry
  obtain ⟨y,out,guard⟩ := errors (name := "pipe2") (v := gpr t 0) call (by decide) space
    (by rw [parent.sp]; exact Nat.le_trans (by decide) entry.low) (.fit parent.buf)
    (by rw [ee,ed]; exact Message.namepipe2) (by rw [ee,ed,ec,eb]; rfl) path len
  rw [code,List.nil_append] at out
  have ret : Binary.Site body1e7f y 0x1f2c :=
    ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code body1e7fFound⟩
  obtain ⟨u,final,regs⟩ := at1f2c ret.tracked
  have sp : stackPtr y = stackPtr e := out.keep 4 (by decide)
  have saved := saveAcross entry.space parent.toSavedSlots sp out.frame
  have last : stackPtr u = stackPtr y := congrFun regs 4
  have buf := out.buf.same final.mem
  have path : Steps check e y :=
    ⟨out.route,fun on => .cons (offAt parent.ip (by decide)) call.trace (guard on)⟩
  have toCall : Steps check t e := (Steps.late pc.route).join (.late pe.route)
  refine ⟨u,(toCall.join path).join (.late final.route),
    ⟨saved.trans (.same last final.mem),
      ⟨final.ready,final.rip,wide,buf.descriptor.image.code body2000Found⟩,buf,?_⟩⟩
  have clear : gpr u 15 = 0 := by rw [regs,out.keep 15 (by decide),ee,ed,ec,eb]; exact zero
  rw [dword,clear]; rfl

theorem failures (errors : ErrorCall) : Failures where
  pipe entry parent code bad zero := by
    obtain ⟨u,path,out⟩ := pipeError (diagnostics errors) entry parent code bad zero
    exact ⟨u,path.route,out⟩
  fork entry parent code := by
    obtain ⟨u,path,out⟩ := forkError (diagnostics errors) entry parent code
    exact ⟨u,path.route,out⟩
  wait entry parent code := by
    obtain ⟨u,path,out⟩ := waitError (diagnostics errors) entry parent code
    exact ⟨u,path.route,out⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run
