import Kernel.Proofs.RunServiceRamfsWriteAllocWord

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read RamfsWrite.hintLoad
stack_read RamfsWrite.leaSum
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev scanKeep := KeepsRegs [1,2,3,6,7,8,9,12,14]

structure Cursor (y : View) (s : Addr) (u : Nat) (pc : Addr) (z : View) : Prop where
  ip : z.pc = pc
  bx : z.regs[3] = bump (64*u)
  r12 : z.regs[12] = bump u
  sp : z.regs[4] = s+16
  bp : z.regs[5] = s+128
  keep : scanKeep y.regs z.regs
  ram : z.ram = scratch y s

def scanPC (u : Nat) : Addr := if u = poolWords then 0x203715 else 0x203640

def scanIdx (y : View) (s : Addr) (u : Nat) : Nat := wordIdx (hintOf y s).toNat u

def scanWord (y : View) (s : Addr) (u : Nat) : Addr := bitmapWord (scratch y s) (scanIdx y s u)

structure Loaded (y : View) (s : Addr) (u : Nat) (pc : Addr) (z : View) : Prop
    extends Cursor y s u pc z where
  si : z.regs[6] = bump (scanIdx y s u)
  word : z.regs[8] = scanWord y s u
  hint : z.regs[14] = hintOf y s

variable {x y z : View} {s : Addr} {i k u : Nat} {m : Ram}

theorem scanStart (h : ColdGuardWrite.Checked x s i k m y) (st : Stack s)
    (hole : blockWord m i x.regs[6] k = 0) (layout : LayoutWord y.ram) :
    SCert 8 y (Cursor y s 0 (scanPC 0)) := by
  have lo := st.lo
  have top := st.hi
  have lay := scratch_layout (y := y) st layout
  apply SCert.atPc (h.pc.trans (ite_eq_left hole))
  s_store ip203616 tame (tame_auto ip203616 bool_true_rfl mxField_rfl) with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 56 8 (by decide)
  · in_stack [h.bp,BitVec.add_assoc]
  s_store ip20361a tame (tame_auto ip20361a bool_true_rfl mxField_rfl) with [h.bp,BitVec.add_assoc]
  · exact st.area.sub 40 8 (by decide)
  · in_stack [h.bp,BitVec.add_assoc]
  s_step ip20361e with []
  refine layout_branch _ (by rfl) (by exact lay) ?_
  try dsimp only
  s_step ip203636 with []
  s_step ip203638 with [Direct.PrepCert.Form.xor32X]
  s_step ip20363b with []
  refine .done ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set]
    rfl
  · simp only [Vector.getElem_set]
    rfl
  · simpa using h.sp
  · simpa using h.bp
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem scanSum (h : Cursor y s u (scanPC u) z) (hu : u < poolWords) :
    SCert 2 z (fun t => Cursor y s u 0x20364b t ∧
      t.regs[6] = hintOf y s + bump u ∧ t.regs[14] = hintOf y s) := by
  have pc : z.pc = 0x203640 := h.ip.trans (ite_eq_right (Nat.ne_of_lt hu))
  refine (Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.hintLoad pc).bind (m := 1) ?_
  rintro v ⟨ip,r14,k1,r1⟩
  refine (Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.leaSum ip).weaken ?_
  rintro t ⟨ip',r6,k2,r2⟩
  have same (j : Nat) (hj : j < 32) (ne6 : j ≠ 6) (ne14 : j ≠ 14) :
      t.regs[j] = z.regs[j] := (k2 j hj ne6).trans (k1 j hj ne14)
  refine ⟨⟨ip',?_,?_,?_,?_,?_,r2.trans (r1.trans h.ram)⟩,?_,?_⟩
  · exact (same 3 (by decide) (by decide) (by decide)).trans h.bx
  · exact (same 12 (by decide) (by decide) (by decide)).trans h.r12
  · exact (same 4 (by decide) (by decide) (by decide)).trans h.sp
  · exact (same 5 (by decide) (by decide) (by decide)).trans h.bp
  · intro j hj free
    refine Eq.trans ?_ (h.keep j hj free)
    simp at free
    exact same j hj (by omega) (by omega)
  · rw [r6,r14,k1 12 (by decide) (by decide),h.r12,h.ram]
  · rw [k2 14 (by decide) (by decide),r14,h.ram]

theorem scanIndex (h : Cursor y s u 0x20364b z)
    (sum : z.regs[6] = hintOf y s + bump u) (hint : z.regs[14] = hintOf y s)
    (lim : y.regs[15] = bump poolWords) (hh : (hintOf y s).toNat < poolWords)
    (hu : u < poolWords) :
    SCert 4 z (fun t => Cursor y s u 0x20365a t ∧
      t.regs[6] = bump (scanIdx y s u) ∧ t.regs[14] = hintOf y s) := by
  have r15 := (h.keep 15 (by decide) (by decide)).trans lim
  have idx := idx_value hh hu
  apply SCert.atPc h.ip
  s_step ip20364b with [r15,sum]
  s_step ip20364e with []
  s_step ip203653 with [r15]
  s_step ip203657 with [Direct.UserMap.sub64]
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,h.ram⟩,?_,?_⟩
  · simpa using h.bx
  · simpa using h.r12
  · simpa using h.sp
  · simpa using h.bp
  · intro j hj free
    have eq := h.keep j hj free
    simp at free
    simpa (disch := omega) using eq
  · first | (simp only [Vector.getElem_set]; exact idx) | simpa [sum,scanIdx] using idx
  · simpa using hint

theorem scanRead (h : Cursor y s u 0x20365a z)
    (si : z.regs[6] = bump (scanIdx y s u)) (hint : z.regs[14] = hintOf y s)
    (lt : scanIdx y s u < poolWords) :
    SCert 1 z (Loaded y s u 0x203662) := by
  apply SCert.atPc h.ip
  s_step ip20365a with [h.ram,si]
  · rw [word_ea]
    exact word_input lt
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,rfl⟩,?_,?_,?_⟩
  · simpa using h.bx
  · simpa using h.r12
  · simpa using h.sp
  · simpa using h.bp
  · intro j hj free
    have eq := h.keep j hj free
    simp at free
    simpa (disch := omega) using eq
  · simpa using si
  · simp only [Vector.getElem_set,word_ea]
    rfl
  · simpa using hint

theorem scanCompare (h : Loaded y s u 0x203662 z) :
    SCert 2 z (Loaded y s u (if scanWord y s u = 0xffffffffffffffff then 0x2036b0 else 0x203668)) := by
  apply SCert.atPc h.ip
  s_step ip203662 with [h.word]
  refine Rules.jcc ip203666 0x2036b0 0x203668 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq]
  exact .done ⟨⟨rfl,h.bx,h.r12,h.sp,h.bp,h.keep,h.ram⟩,h.si,h.word,h.hint⟩

theorem scanLoad (h : Cursor y s u (scanPC u) z)
    (lim : y.regs[15] = bump poolWords) (hh : (hintOf y s).toNat < poolWords)
    (hu : u < poolWords) :
    SCert 9 z (Loaded y s u (if scanWord y s u = 0xffffffffffffffff then 0x2036b0 else 0x203668)) := by
  refine (scanSum h hu).bind (m := 7) ?_
  rintro v ⟨hv,sum,hint⟩
  refine (scanIndex hv sum hint lim hh hu).bind (m := 3) ?_
  rintro t ⟨ht,si,r14⟩
  exact (scanRead ht si r14 (wordIdx_lt hh hu)).bind fun _ a => scanCompare a

theorem skipBits (h : Cursor y s u 0x2036b0 z) :
    SCert 3 z (Cursor y s u 0x203705) := by
  apply SCert.atPc h.ip
  s_step ip2036b0 with []
  s_step ip2036b5 with [Direct.PrepCert.Form.testByte]
  refine Rules.jcc ip2036b8 0x203705 0x2036ba (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine .done ⟨rfl,?_,?_,?_,?_,?_,h.ram⟩
  · simpa using h.bx
  · simpa using h.r12
  · simpa using h.sp
  · simpa using h.bp
  · intro j hj free
    have eq := h.keep j hj free
    simp at free
    simpa (disch := omega) using eq

theorem bxNext (u : Nat) : bump (64*u) + 64#64 = bump (64*(u+1)) := by
  rw [Nat.mul_succ]
  exact bump_add _ _

theorem nextWord (h : Cursor y s u 0x203705 z) (lim : y.regs[15] = bump poolWords)
    (hu : u < poolWords) : SCert 4 z (Cursor y s (u+1) (scanPC (u+1))) := by
  have r15 := (h.keep 15 (by decide) (by decide)).trans lim
  apply SCert.atPc h.ip
  s_step ip203705 with [h.r12,bump_next]
  s_step ip203708 with [h.bx,bxNext]
  s_step ip20370c with [r15,bump_next]
  refine Rules.jcc32 ip20370f 0x203640 0x203715 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine .done ⟨?_,?_,?_,?_,?_,?_,h.ram⟩
  · exact bump_branch (u+1) hu (by rw [pool_words]; decide) _ _
  · first | (simp; done) | simpa using bxNext u
  · simp
  · simpa using h.sp
  · simpa using h.bp
  · intro j hj free
    have eq := h.keep j hj free
    simp at free
    simpa (disch := omega) using eq

theorem fullWords (h : Cursor y s 0 (scanPC 0) z) (lim : y.regs[15] = bump poolWords)
    (hh : (hintOf y s).toNat < poolWords) (hu : u ≤ poolWords)
    (full : ∀ v, v < u → scanWord y s v = 0xffffffffffffffff) :
    SCert (16*u) z (Cursor y s u (scanPC u)) := by
  induction u with
  | zero => exact .done h
  | succ u ih =>
    rw [Nat.mul_succ]
    refine (ih (by omega) (fun v hv => full v (by omega))).bind ?_
    intro t ht
    have load := scanLoad ht lim hh hu
    rw [ite_eq_left (full u (by omega))] at load
    refine load.bind (m := 7) fun _ a => ?_
    exact (skipBits a.toCursor).bind fun _ b => nextWord b lim hu

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
