import Kernel.Proofs.UserInstrFarReturnsIretReads

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

def zext {w : Int} (x : Runtime.Bits w) : Addr := BitVec.ofNat 64 x.toNat

variable {w : Int} {t t1 t2 t3 : BusCpu} {seg : Segment}

theorem sizeOK (width : w = 16 ∨ w = 32 ∨ w = 64) : (w == 16 || w == 32 || w == 64) = true := by
  rcases width with rfl | rfl | rfl <;> rfl

theorem zext_run (width : w = 16 ∨ w = 32 ∨ w = 64) (x : Runtime.Bits w) (t : BusCpu) :
    (Std.Bits.Zero_Extend (source_size := w) x 64 : Walk.Action Addr).run t = (.ok (zext x),t) := by
  rcases width with rfl | rfl | rfl <;> rfl

variable [inst : Bindings] {i : Fin 16}

theorem readAfterCS_ok (width : w = 16 ∨ w = 32 ∨ w = 64) {a g : Addr} {sel : Segment_Selector}
    {v : Runtime.Bits w × Addr} (h : (Pop_Stack seg a w w).run t = (.ok v,t1)) :
    (Emulate_Stack_Return_Read_After_CS .IRET_Header sel seg a w w g).run t = (.ok v,t1) := by
  unfold Emulate_Stack_Return_Read_After_CS
  simp only [sizeOK width,assert_of_true,pure_bind]
  exact specM_tryCatch_run _ _ h

theorem readAfterCS_error (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t1)
    (ldtr : t1.LDTR = mkNullSeg false) (stack : t1.SS.is_stack = some true) (hseg : seg = t1.SS)
    (width : w = 16 ∨ w = 32 ∨ w = 64) (sel : Segment_Selector) (a g : Addr) (rf : Exception_Info)
    (h : (Pop_Stack seg a w w).run t = (.error (.raised (.Exception_Info rf)),t1)) :
    (Emulate_Stack_Return_Read_After_CS .IRET_Header sel seg a w w g).run t =
      (.error (.raised (.Exception_Info rf)),t1) := by
  subst hseg
  unfold Emulate_Stack_Return_Read_After_CS
  simp only [sizeOK width,assert_of_true,pure_bind]
  refine (tryCatch_error _ _ h).trans ?_
  exact specM_bind_run_error _ _ (validationCS o hw ldtr stack sel rf g width)

theorem transfer_ok (width : w = 16 ∨ w = 32 ∨ w = 64) {a o2 o3 r1 r2 after : Addr}
    {ip fl : Runtime.Bits w} {sel : BitVec 16}
    (p1 : (Pop_Stack seg a w w).run t = (.ok (ip,r1),t1))
    (p2 : (Pop_Stack seg r1 16 w).run t1 = (.ok (sel,r2),t2))
    (p3 : (Pop_Stack seg r2 w w).run t2 = (.ok (fl,after),t3)) :
    (Emulate_Buffered_Stack_Return_Header_Transfer w seg a ⟨.Return_RIP,w,a⟩
      ⟨.Return_CS,16,o2⟩ ⟨.Return_Flags,w,o3⟩).run t = (.ok (ip,sel,fl,after),t3) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [sizeOK width,beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with p1
  spec_bind_with p2
  spec_bind_with (readAfterCS_ok width p3)
  rfl

theorem transfer_fail1 (width : w = 16 ∨ w = 32 ∨ w = 64) {a o2 o3 : Addr} {e : Prefix.Error}
    (p1 : (Pop_Stack seg a w w).run t = (.error e,t1)) :
    (Emulate_Buffered_Stack_Return_Header_Transfer w seg a ⟨.Return_RIP,w,a⟩
      ⟨.Return_CS,16,o2⟩ ⟨.Return_Flags,w,o3⟩).run t = (.error e,t1) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [sizeOK width,beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  exact specM_bind_run_error _ _ p1

theorem transfer_fail2 (width : w = 16 ∨ w = 32 ∨ w = 64) {a o2 o3 r1 : Addr}
    {ip : Runtime.Bits w} {e : Prefix.Error}
    (p1 : (Pop_Stack seg a w w).run t = (.ok (ip,r1),t1))
    (p2 : (Pop_Stack seg r1 16 w).run t1 = (.error e,t2)) :
    (Emulate_Buffered_Stack_Return_Header_Transfer w seg a ⟨.Return_RIP,w,a⟩
      ⟨.Return_CS,16,o2⟩ ⟨.Return_Flags,w,o3⟩).run t = (.error e,t2) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [sizeOK width,beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with p1
  exact specM_bind_run_error _ _ p2

theorem transfer_fail3 (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t3)
    (ldtr : t3.LDTR = mkNullSeg false) (stack : t3.SS.is_stack = some true) (hseg : seg = t3.SS)
    (width : w = 16 ∨ w = 32 ∨ w = 64) {a o2 o3 r1 r2 : Addr}
    {ip : Runtime.Bits w} {sel : BitVec 16} {rf : Exception_Info}
    (p1 : (Pop_Stack seg a w w).run t = (.ok (ip,r1),t1))
    (p2 : (Pop_Stack seg r1 16 w).run t1 = (.ok (sel,r2),t2))
    (p3 : (Pop_Stack seg r2 w w).run t2 = (.error (.raised (.Exception_Info rf)),t3)) :
    (Emulate_Buffered_Stack_Return_Header_Transfer w seg a ⟨.Return_RIP,w,a⟩
      ⟨.Return_CS,16,o2⟩ ⟨.Return_Flags,w,o3⟩).run t =
      (.error (.raised (.Exception_Info rf)),t3) := by
  unfold Emulate_Buffered_Stack_Return_Header_Transfer
  simp only [sizeOK width,beq_self_eq_true,Bool.or_true,assert_of_true,pure_bind]
  spec_bind_with p1
  spec_bind_with p2
  exact specM_bind_run_error _ _ (readAfterCS_error o hw ldtr stack hseg width sel r2 a rf p3)

theorem header_eq (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t)
    (stack : t.SS.is_stack = some true) (a : Addr) (width : w = 16 ∨ w = 32 ∨ w = 64) :
    ∃ o2 o3 : Addr, ∀ (r : Result (Runtime.Bits w × BitVec 16 × Runtime.Bits w × Addr))
      (t' : BusCpu),
      (Emulate_Buffered_Stack_Return_Header_Transfer w t.SS a ⟨.Return_RIP,w,a⟩
        ⟨.Return_CS,16,o2⟩ ⟨.Return_Flags,w,o3⟩).run t = (r,t') →
      (Emulate_Buffered_Stack_Return_Header w t.SS a).run t = (r,t') := by
  obtain ⟨o2,o3,plan⟩ := header_plan o hw stack a width
  refine ⟨o2,o3,fun r t' h => ?_⟩
  unfold Emulate_Buffered_Stack_Return_Header
  simp only [sizeOK width,assert_of_true,pure_bind]
  spec_bind_with plan
  exact h

theorem iretPop_ok (width : w = 16 ∨ w = 32 ∨ w = 64) {ip fl : Runtime.Bits w}
    {sel : BitVec 16} {after : Addr}
    (hdr : (Emulate_Buffered_Stack_Return_Header w t.SS (stackPtr t)).run t =
      (.ok (ip,sel,fl,after),t3)) :
    (Iret_Pop_RIP_CS_Flags w).run t =
      (.ok (zext ip,sel,Runtime.assignSlice t3.RFLAGS 0 w fl,after),t3) := by
  unfold Iret_Pop_RIP_CS_Flags
  simp only [sizeOK width,assert_of_true,pure_bind]
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  spec_bind_with hdr
  spec_bind_with (get_run t3)
  spec_bind_with (zext_run width ip t3)
  rfl

theorem iretPop_error (width : w = 16 ∨ w = 32 ∨ w = 64) {e : Prefix.Error}
    (hdr : (Emulate_Buffered_Stack_Return_Header w t.SS (stackPtr t)).run t = (.error e,t3)) :
    (Iret_Pop_RIP_CS_Flags w).run t = (.error e,t3) := by
  unfold Iret_Pop_RIP_CS_Flags
  simp only [sizeOK width,assert_of_true,pure_bind]
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  exact specM_bind_run_error _ _ hdr

end Kernel.Proofs.Direct.UserInstr.Iret
