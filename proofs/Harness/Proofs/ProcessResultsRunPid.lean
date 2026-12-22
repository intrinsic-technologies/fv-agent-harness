import Harness.Proofs.ProcessResultsRunPrinting
import Harness.Proofs.ProcessResultsRunWait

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

private theorem at1d3e (h : ToolsTrace.Cursor body1c35 origin s 0x1d3e) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d45 ∧
      gpr t = setReg (gpr s) 15 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d45
    (lea_r64_effect_step 0x100001d3e 0x4c (by decide) 7 (.rip 0xa2bb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d3e 0x4c (by decide) 7 (.rip 0xa2bb) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

private theorem at1d45 (h : ToolsTrace.Cursor body1c35 origin s 0x1d45) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d4c ∧
      gpr t = setReg (gpr s) 6 (0x1000030a1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d4c
    (lea_r64_effect_step 0x100001d45 0x48 (by decide) 6 (.rip 0x1355) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001d45 0x48 (by decide) 6 (.rip 0x1355) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at1d4c (h : ToolsTrace.Cursor body1c35 origin s 0x1d4c) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d4f ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d4f
    (mov_r64_r64_effect_step 0x100001d4c 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d4c 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem call1d4f (h : Binary.Site body1c35 s 0x1d4f)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x1d54) :=
  ToolsTrace.direct h room 0x1190 0x1d54 0xfffff43c rfl rfl rfl rfl (by decide)

private theorem at1d54 (h : ToolsTrace.Cursor body1c35 origin s 0x1d54) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d57 ∧
      gpr t = setReg (gpr s) 7 (gpr s 15) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d57
    (mov_r64_r64_effect_step 0x100001d54 0x4c 0xff (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d54 0x4c 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at1d57 (h : ToolsTrace.Cursor body1c35 origin s 0x1d57) :
    ∃ t, ToolsTrace.Cursor body1c35 origin t 0x1d5a ∧
      gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1d5a
    (mov_r64_r64_effect_step 0x100001d57 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001d57 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem call1d5a (h : Binary.Site body1c35 s 0x1d5a)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1330 (pcAt 0x1d5f) :=
  ToolsTrace.direct h room 0x1330 0x1d5f 0xfffff5d1 rfl rfl rfl rfl (by decide)

theorem printPid (signed : Signing check)
    (signedLength : ∀ w : Word, (literal (toString w.toInt)).length ≤ 20)
    (entry : Entry s f a) (parent : Parent a s t 0x1d3e)
    (pid : (gpr t 14).toInt = Int.ofNat child) (small : v < 2^32)
    (load : memLoad t.external (gpr t 5 + (-128#64)) 32 = BitVec.ofNat 32 v)
    (count : (gpr t 3).toNat = out.length) (bound : out.length ≤ ResultIO.captureLimit)
    (data : Resident t.external 0x100042350 out) :
    ∃ u, Printing check s t u v out (literal "[pid " ++ literal (toString child)) 0x1d5f ∧
      (literal "[pid " ++ literal (toString child)).length ≤ 25 := by
  have addr := (parent.statusPtr entry).1
  rw [← parent.sp] at addr
  have p : Printing check s t t v out [] 0x1d3e :=
    ⟨.nil _,parent.ready,parent.ip,entry.space,parent.toSavedSlots,room entry parent.sp,
      parent.buf,addr,load,small,bound,count,data⟩
  have digits := signedLength (gpr t 14)
  rw [pid,show toString (Int.ofNat child) = toString child from rfl] at digits
  have head : (literal "[pid ").length = 5 := rfl
  obtain ⟨b,pb,eb⟩ := at1d3e (p.site body1c35Found).tracked
  obtain ⟨c,pc,ec⟩ := at1d45 pb
  obtain ⟨d,pd,ed⟩ := at1d4c pc
  have q := p.step pd (by change gpr d 4 = _; rw [ed,ec,eb]; rfl)
    (by rw [ed,ec,eb]; rfl) (by rw [ed,ec,eb]; rfl)
  obtain ⟨pushed,call⟩ := call1d4f pd.toSite (pushRoom q.buf.image q.room)
  obtain ⟨e,next,childReg,bufReg⟩ := q.message .pid
    (by rw [ed,ec,eb]; rfl) (by rw [ed,ec]; rfl)
    (by decide) (by decide) call (by decide)
  obtain ⟨g,pg,eg⟩ := at1d54 (next.site body1c35Found).tracked
  obtain ⟨h,ph,eh⟩ := at1d57 pg
  have r := next.step ph (by change gpr h 4 = _; rw [eh,eg]; rfl)
    (by rw [eh,eg]; rfl) (by rw [eh,eg]; rfl)
  obtain ⟨pushed',call'⟩ := call1d5a ph.toSite (pushRoom r.buf.image r.room)
  have ptr : gpr e 15 = 0x10000c000 := by rw [bufReg,ed,ec,eb]; rfl
  have pid' : (gpr e 14).toInt = Int.ofNat child := by rw [childReg,ed,ec,eb]; exact pid
  obtain ⟨u,done,_⟩ := r.decimal (n := child) signed (by rw [eh,eg]; exact ptr)
    (by rw [eh,eg]; exact pid') (by rw [List.nil_append]; omega) call' (by decide)
  exact ⟨u,done,by rw [List.length_append]; omega⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run
