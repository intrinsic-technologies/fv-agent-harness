import Kernel.Proofs.UserAccessRequest

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.maxSteps 480

variable {n : Nat} {s : BusCpu} {i : Fin 16} {seg : Segment} {off a : Addr}

noncomputable def writeTail [Bindings] (v : BitVec n) (release ovr : Bool) (ty : Memory_Type)
    (nt : Bool) (initial : Address_Translation) : Walk.Action Unit := do
  let mut p := initial
  if release then
    Unimplemented_Feature "Logical_Mem_Write(release_lock=>True)" true false
  if ovr then
    p := retype p ty
  else
    if nt then
      if !((p.translation1.memory_type == .Memory_Type_Strong_Uncacheable) ||
          (p.translation1.memory_type == .Memory_Type_Write_Protected)) then
        p := retype p .Memory_Type_Write_Combining
  Physical_Mem_Write p n v

variable [inst : Bindings]

theorem writeStart (h : UserState.Hardware inst i s) (w : Width n) (seg : Segment)
    (off : Addr) (v : BitVec n) (align : Memory_Alignment_Type) (release ovr : Bool)
    (ty : Memory_Type) (nt : Bool) :
    (Logical_Mem_Write (size := n) seg off v align release ovr ty nt).run s =
      (request seg off n align .Memory_Write true (writeTail v release ovr ty nt)).run s := by
  unfold Logical_Mem_Write
  rw [accelerated_eq_self]
  unfold Logical_Mem_Write.source
  rw [w.valid]
  simp only [assert_of_true, pure_bind]
  rw [specM_bind_run _ _ (checkWritePermission_run_of_mode s seg
    (in64BitMode_of_flatCode64 h.flat h.machine.lma))]
  rfl

theorem writeEnd {m : Ram} {p : Address_Translation} (hw : Attempt inst m i s)
    (backed : UserRun.SlotBacked m i) (span : Span i p (n/8))
    (wb : p.translation1.memory_type = .Memory_Type_Write_Back)
    (w : Width n) (v : BitVec n) (release ovr : Bool) (ty : Memory_Type) (nt : Bool) :
    (writeTail v release ovr ty nt p).run s =
      (.ok (),{s with external := storeBytes (writes p v) s.external,
                      traceEventsRev := ("isa.memory","store") :: s.traceEventsRev}) := by
  have reg := span.write w.bounds.2.2 backed hw v
  have wc := (span.retype .Memory_Type_Write_Combining).write w.bounds.2.2 backed hw v
  have other := (span.retype ty).write w.bounds.2.2 backed hw v
  unfold writeTail
  simp only [wb]
  cases release <;> cases ovr <;> cases nt <;>
    first | exact reg | exact wc | exact other

theorem write (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off a)
    (w : Width n) (v : BitVec n) (align : Memory_Alignment_Type)
    (release ovr : Bool) (ty : Memory_Type) (nt : Bool) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Logical_Mem_Write (size := n) seg off v align release ovr ty nt).run z =
        (.error e,afterFetches z 1)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Logical_Mem_Write (size := n) seg off v align release ovr ty nt).run z =
        (.ok (),afterStore z ops)) := by
  rcases prepare h holes backed hs w align .Memory_Write true (writeTail v release ovr ty nt)
    with ⟨e,err,fail⟩ | ⟨p,span,wb,run⟩
  · exact .inl ⟨e,err,fun z hz =>
      (writeStart (variantHardware h hz) w seg off v align release ovr ty nt).trans (fail z hz)⟩
  · refine .inr ⟨_,span.confined v,?_⟩
    intro z hz
    rw [writeStart (variantHardware h hz) w,run z hz]
    exact writeEnd (variantAttempt h hz 1) backed span wb w v release ovr ty nt

end Kernel.Proofs.Direct.UserAccess
