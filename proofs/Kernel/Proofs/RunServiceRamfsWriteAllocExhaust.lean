import Kernel.Proofs.RunServiceRamfsWriteAllocLoop

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s : Addr} {i k : Nat} {w : InitialWorld}

theorem scratch_frame (y : View) (st : Stack s) :
    Frame (fun p => ¬ Window s.toNat 136 p) y.ram (scratch y s) := by
  have := st.hi
  unfold scratch
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem scratch_changed (y : View) (st : Stack s) :
    Changed w s i y.ram (scratch y s) := by
  apply Changed.localOnly (scratch_frame y st)
  intro p hp
  unfold scratch
  exact memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hp)

theorem scratch_records (y : View) (st : Stack s) : Frame Records y.ram (scratch y s) := by
  have := st.lo
  apply (scratch_frame y st).mono
  intro p hp
  unfold Records at hp
  unfold Window
  omega

theorem scratch_state (st : Stack s) (old : ColdGuardWrite.State w y.ram) :
    ColdGuardWrite.State w (scratch y s) :=
  old.frame (scratch_records y st) (scratch_changed (w := w) (i := 0) y st).keep

theorem scratch_locals (st : Stack s) (old : Locals x s i y.ram) :
    Locals x s i (scratch y s) := by
  have := st.hi
  apply old.frame st
  unfold scratch
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [live,Window,BitVec.toNat_add]; intros; omega)

theorem scratch_count (h : Piece x s i k y) : memLoad (scratch y s) (s+40) 64 = bump k :=
  (word64_at _ _ _).trans h.done

theorem scratch_slot (h : Piece x s i k y) (st : Stack s) :
    memLoad (scratch y s) (s+56) 64 = blkAddr i (blockIndex x.regs[6] k) := by
  have := st.hi
  unfold scratch
  rw [read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega),word64_at]
  exact h.ptr

structure NoPage (x y : View) (s ip : Addr) (z : View) : Prop extends GapRegs x s z where
  pc : z.pc = ip
  result : z.regs[2] = 0xffffffffffffffe4
  lim : z.regs[15] = bump poolWords
  ram : z.ram = scratch y s

theorem scanFailure (h : Cursor y s poolWords (scanPC poolWords) z)
    (src : Piece x s i k y) (st : Stack s) : SCert 4 z (NoPage x y s 0x203740) := by
  have loc := scratch_locals st src.locals
  have pos := loc.pos
  have len := loc.len
  have pc : z.pc = 0x203715 := h.ip.trans (ite_eq_left rfl)
  have limit := (h.keep 15 (by decide) (by decide)).trans src.limit
  have upper : Upper x z := fun j hj high =>
    (h.keep j hj (by simp; omega)).trans (src.upper j hj high)
  apply SCert.atPc pc
  s_step ip203715 with [h.bp,h.ram,BitVec.add_assoc,pos]
  · exact st.inputs.sub 64 8 (by decide)
  s_step ip203719 with [h.bp,BitVec.add_assoc,len]
  · exact st.inputs.sub 72 8 (by decide)
  s_step ip20371d with []
  s_jump ip203724 to 0x203740
  refine .done ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · first | (simp; done) | simpa using pos
  · first | (simp; done) | simpa using len
  · intro j hj high
    simpa (disch := omega) using upper j hj high
  · simp
  · simpa using limit

theorem failureCode (h : NoPage x y s 0x203740 z) (st : Stack s) :
    SCert 4 z (fun t => NoPage x y s 0x203757 t ∧ t.regs[0] = 3) := by
  apply SCert.atPc h.pc
  s_step ip203740 with [h.result]
  s_step ip203743 with [h.bp,BitVec.add_assoc]
  · exact st.inputs.sub 56 8 (by decide)
  refine Rules.jcc ip203747 0x203752 0x203749 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  s_step ip203752 with []
  refine .done ⟨⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,h.ram⟩,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · simpa using h.result
  · simpa using h.lim
  · simp

theorem failureRestore (h : NoPage x y s 0x203757 z)
    (ax : z.regs[0] = 3) (src : Piece x s i k y) (st : Stack s) :
    SCert 5 z (fun t => LoopRegs x s k t ∧ t.pc = 0x2035c3 ∧
      t.regs[0] = 3 ∧ t.ram = scratch y s) := by
  have dx : z.regs[2] = 0xffffffffffffffe4 := h.result
  have bp : z.regs[5] = s+128 := h.bp
  have ram : z.ram = scratch y s := h.ram
  have count := scratch_count src
  apply SCert.atPc h.pc
  s_step ip203757 with [dx]
  s_step ip20375a with [bp,ram,BitVec.add_assoc,count]
  · exact st.inputs.sub 40 8 (by decide)
  s_step ip20375e with [bp,BitVec.add_assoc]
  · exact st.inputs.sub 56 8 (by decide)
  refine Rules.jcc32 ip203762 0x203580 0x203768 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  s_jump ip203768 to 0x2035c3
  refine .done ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl,?_,rfl⟩
  · simpa using h.sp
  · simpa using bp
  · simpa using h.bx
  · simpa using h.r14
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · first | (simp; done) | simpa using count
  · simpa using h.lim
  · simpa using ax

theorem exhausted (h : Cursor y s poolWords (scanPC poolWords) z)
    (src : Piece x s i k y) (st : Stack s) :
    SCert 15 z (fun t => t.pc = 0x203771 ∧ LoopRegs x s k t ∧ t.ram = scratch y s) := by
  refine (scanFailure h src st).bind (m := 11) fun _ a => ?_
  refine (failureCode a st).bind (m := 7) ?_
  rintro v ⟨b,ax⟩
  refine (failureRestore b ax src st).bind (m := 2) ?_
  rintro t ⟨loop,ip,err,ram⟩
  rw [← ram]
  exact Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.failed loop ip err

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
