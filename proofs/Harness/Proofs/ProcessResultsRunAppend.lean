import Harness.Proofs.ProcessResultsRunReason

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

private theorem at2033 (h : ToolsTrace.Cursor body2000 origin s 0x2033) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2035 ∧
      gpr t = setReg (gpr s) 6 ((dword s 0).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2035
    (mov_r32_r32_effect_step 0x100002033 0xc6 (by decide))
    (mov_r32_r32_effect_exact 0x100002033 0xc6 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at2035 (h : ToolsTrace.Cursor body2000 origin s 0x2035) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x203c ∧
      gpr t = setReg (gpr s) 14 (0x10000c000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x203c
    (lea_r64_effect_step 0x100002035 0x4c (by decide) 6 (.rip 0x9fc4) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002035 0x4c (by decide) 6 (.rip 0x9fc4) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 14) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem at203c (h : ToolsTrace.Cursor body2000 origin s 0x203c) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x203f ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x203f
    (mov_r64_r64_effect_step 0x10000203c 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000203c 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem call203f (h : Binary.Site body2000 s 0x203f)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1330 (pcAt 0x2044) :=
  ToolsTrace.direct h room 0x1330 0x2044 0xfffff2ec rfl rfl rfl rfl (by decide)

private theorem at2044 (h : ToolsTrace.Cursor body2000 origin s 0x2044) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x204b ∧
      gpr t = setReg (gpr s) 6 (0x10000317c) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x204b
    (lea_r64_effect_step 0x100002044 0x48 (by decide) 6 (.rip 0x1131) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002044 0x48 (by decide) 6 (.rip 0x1131) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at204b (h : ToolsTrace.Cursor body2000 origin s 0x204b) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x204e ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x204e
    (mov_r64_r64_effect_step 0x10000204b 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000204b 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem call204e (h : Binary.Site body2000 s 0x204e)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1190 (pcAt 0x2053) :=
  ToolsTrace.direct h room 0x1190 0x2053 0xfffff13d rfl rfl rfl rfl (by decide)

private theorem at2053 (h : ToolsTrace.Cursor body2000 origin s 0x2053) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x205a ∧
      gpr t = setReg (gpr s) 6 (0x100042350) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x205a
    (lea_r64_effect_step 0x100002053 0x48 (by decide) 6 (.rip 0x402f6) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100002053 0x48 (by decide) 6 (.rip 0x402f6) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at205a (h : ToolsTrace.Cursor body2000 origin s 0x205a) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x205d ∧
      gpr t = setReg (gpr s) 7 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x205d
    (mov_r64_r64_effect_step 0x10000205a 0x4c 0xf7 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000205a 0x4c 0xf7 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem at205d (h : ToolsTrace.Cursor body2000 origin s 0x205d) :
    ∃ t, ToolsTrace.Cursor body2000 origin t 0x2060 ∧
      gpr t = setReg (gpr s) 2 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x2060
    (mov_r64_r64_effect_step 0x10000205d 0x48 0xda (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000205d 0x48 0xda (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem call2060 (h : Binary.Site body2000 s 0x2060)
    (room : DataWritable s (pushAddr s) 8) : ∃ t, ToolsTrace.Pushed s t 0x1130 (pcAt 0x2065) :=
  ToolsTrace.direct h room 0x1130 0x2065 0xfffff0cb rfl rfl rfl rfl (by decide)

private theorem appendNumber (signed : Signing check)
    (signedLength : ∀ w : Word, (literal (toString w.toInt)).length ≤ 20)
    (p : Printing check s origin t v out xs 0x2033)
    (value : (dword t 0).toNat = number v) (size : xs.length ≤ 45) :
    ∃ u, Printing check s origin u v out (xs ++ literal (toString (number v))) 0x2044 ∧
      gpr u 14 = 0x10000c000 ∧ (xs ++ literal (toString (number v))).length ≤ 65 := by
  obtain ⟨b,pb,eb⟩ := at2033 (p.site body2000Found).tracked
  obtain ⟨c,pc,ec⟩ := at2035 pb
  obtain ⟨d,pd,ed⟩ := at203c pc
  have q := p.step pd (by change gpr d 4 = _; rw [ed,ec,eb]; rfl)
    (by rw [ed,ec,eb]; rfl) (by rw [ed,ec,eb]; rfl)
  have num : (gpr d 6).toInt = Int.ofNat (number v) := by
    rw [ed,ec,eb]
    change ((dword t 0).setWidth 64).toInt = _
    have h : ((dword t 0).setWidth 64).toNat = (dword t 0).toNat :=
      BitVec.toNat_setWidth_of_le (by decide)
    have bound := (dword t 0).isLt
    rw [BitVec.toInt_eq_toNat_of_lt (by omega),h,value]
    rfl
  have digits := signedLength (gpr d 6)
  rw [num,show toString (Int.ofNat (number v)) = toString (number v) from rfl] at digits
  obtain ⟨b',call⟩ := call203f pd.toSite (pushRoom q.buf.image q.room)
  obtain ⟨u,done,ptr⟩ := q.decimal signed (by rw [ed,ec]; rfl) num (by omega) call (by decide)
  exact ⟨u,done,by rw [ptr,ed,ec]; rfl,by rw [List.length_append]; omega⟩

private theorem appendCapture (p : Printing check s origin t v out xs 0x2044)
    (ptr : gpr t 14 = 0x10000c000) (size : xs.length ≤ 65) :
    ∃ u, Printing check s origin u v out (xs ++ literal "]\n" ++ out) 0x2065 := by
  obtain ⟨b,pb,eb⟩ := at2044 (p.site body2000Found).tracked
  obtain ⟨c,pc,ec⟩ := at204b pb
  have q := p.step pc (by change gpr c 4 = _; rw [ec,eb]; rfl)
    (by rw [ec,eb]; rfl) (by rw [ec,eb]; rfl)
  obtain ⟨pushed,call⟩ := call204e pc.toSite (pushRoom q.buf.image q.room)
  have len : (literal "]\n").length = 2 := rfl
  obtain ⟨d,next,saved,_⟩ := q.message .endStatus (by rw [ec,eb]; exact ptr)
    (by rw [ec,eb]; rfl) (by omega) (by omega) call (by decide)
  have buf : gpr d 14 = 0x10000c000 := by rw [saved,ec,eb]; exact ptr
  obtain ⟨e,pe,ee⟩ := at2053 (next.site body2000Found).tracked
  obtain ⟨g,pg,eg⟩ := at205a pe
  obtain ⟨h,ph,eh⟩ := at205d pg
  have ready := next.step ph (by change gpr h 4 = _; rw [eh,eg,ee]; rfl)
    (by rw [eh,eg,ee]; rfl) (by rw [eh,eg,ee]; rfl)
  obtain ⟨pushed',call'⟩ := call2060 ph.toSite (pushRoom ready.buf.image ready.room)
  exact ready.capture (by rw [eh,eg,ee]; exact buf) (by rw [eh,eg,ee]; rfl)
    (by rw [eh]; rfl) (by rw [List.length_append]; omega) call' (by decide)

theorem appendReport (signed : Signing check)
    (signedLength : ∀ w : Word, (literal (toString w.toInt)).length ≤ 20)
    (p : Printing check s origin t v out (literal "[pid " ++ literal (toString child)) 0x1d5f)
    (size : (literal "[pid " ++ literal (toString child)).length ≤ 25) :
    ∃ u, Printing check s origin u v out (ResultIO.exitReport child v ++ out) 0x2065 := by
  obtain ⟨b,q,num,small⟩ := printReason p size
  obtain ⟨c,r,ptr,limit⟩ := appendNumber signed signedLength q num small
  rw [reportBytes]
  exact appendCapture r ptr limit

end JobChannel.HTTPS.Agent.ProcessResults.Run
