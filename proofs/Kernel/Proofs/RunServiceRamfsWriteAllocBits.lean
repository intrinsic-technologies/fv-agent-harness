import Kernel.Proofs.RunServiceRamfsWriteAllocExhaust

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s pc : Addr} {u k j : Nat} {w : InitialWorld}

def page (j k : Nat) : Addr := ((bump j <<< 18) + 0x100000000) + bump (4096*k)

structure Chosen (y : View) (s : Addr) (u : Nat) (pc : Addr) (z : View) : Prop
    extends Loaded y s u pc z where
  reduce : hintOf y s + bump u - z.regs[2] = bump (scanIdx y s u)

structure BitCursor (y : View) (s : Addr) (u k : Nat) (pc : Addr) (z : View) : Prop
    extends Chosen y s u pc z where
  cx : z.regs[1] = bump k
  di : z.regs[7] = page (scanIdx y s u) k

theorem Chosen.move (a : Chosen y s u pc z) {t : View} {ip : Addr}
    (next : t.pc = ip) (ram : t.ram = z.ram) (same : KeepsRegs [1,7,9] z.regs t.regs) :
    Chosen y s u ip t := by
  refine ⟨⟨⟨next,?_,?_,?_,?_,?_,ram.trans a.ram⟩,?_,?_,?_⟩,?_⟩
  · exact (same 3 (by decide) (by decide)).trans a.bx
  · exact (same 12 (by decide) (by decide)).trans a.r12
  · exact (same 4 (by decide) (by decide)).trans a.sp
  · exact (same 5 (by decide) (by decide)).trans a.bp
  · exact a.keep.trans (same.mono (by simp))
  · exact (same 6 (by decide) (by decide)).trans a.si
  · exact (same 8 (by decide) (by decide)).trans a.word
  · exact (same 14 (by decide) (by decide)).trans a.hint
  · rw [same 2 (by decide) (by decide)]
    exact a.reduce

theorem selectedIndex (h : Cursor y s u 0x20364b z)
    (sum : z.regs[6] = hintOf y s + bump u) (hint : z.regs[14] = hintOf y s)
    (lim : y.regs[15] = bump poolWords) (hh : (hintOf y s).toNat < poolWords)
    (hu : u < poolWords) :
    SCert 4 z (fun t => Cursor y s u 0x20365a t ∧ t.regs[6] = bump (scanIdx y s u) ∧
      t.regs[14] = hintOf y s ∧ hintOf y s + bump u - t.regs[2] = bump (scanIdx y s u)) := by
  have r15 := (h.keep 15 (by decide) (by decide)).trans lim
  have idx := idx_value hh hu
  apply SCert.atPc h.ip
  s_step ip20364b with [r15,sum]
  s_step ip20364e with []
  s_step ip203653 with [r15]
  s_step ip203657 with [Direct.UserMap.sub64]
  refine .done ⟨⟨rfl,?_,?_,?_,?_,?_,h.ram⟩,?_,?_,?_⟩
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
  · first | (simp only [Vector.getElem_set]; exact idx) | simpa [sum,scanIdx] using idx

theorem selectedRead (h : Cursor y s u 0x20365a z)
    (si : z.regs[6] = bump (scanIdx y s u)) (hint : z.regs[14] = hintOf y s)
    (red : hintOf y s + bump u - z.regs[2] = bump (scanIdx y s u))
    (lt : scanIdx y s u < poolWords) :
    SCert 1 z (Chosen y s u 0x203662) := by
  apply SCert.atPc h.ip
  s_step ip20365a with [h.ram,si]
  · rw [word_ea]
    exact word_input lt
  refine .done ⟨⟨⟨rfl,?_,?_,?_,?_,?_,rfl⟩,?_,?_,?_⟩,?_⟩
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
  · simpa using red

theorem selectedCompare (h : Chosen y s u 0x203662 z)
    (partialWord : scanWord y s u ≠ 0xffffffffffffffff) :
    SCert 2 z (Chosen y s u 0x203668) := by
  apply SCert.atPc h.ip
  s_step ip203662 with [h.word]
  refine Rules.jcc ip203666 0x2036b0 0x203668 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq]
  apply SCert.done
  exact h.move (ite_eq_right partialWord) rfl (KeepsRegs.refl _ _)

theorem selectedLoad (h : Cursor y s u (scanPC u) z)
    (lim : y.regs[15] = bump poolWords) (hh : (hintOf y s).toNat < poolWords)
    (hu : u < poolWords) (partialWord : scanWord y s u ≠ 0xffffffffffffffff) :
    SCert 9 z (Chosen y s u 0x203668) := by
  refine (scanSum h hu).bind (m := 7) ?_
  rintro v ⟨hv,sum,hint⟩
  refine (selectedIndex hv sum hint lim hh hu).bind (m := 3) ?_
  rintro t ⟨ht,si,r14,red⟩
  exact (selectedRead ht si r14 red (wordIdx_lt hh hu)).bind fun _ a =>
    selectedCompare a partialWord

theorem shiftResult (f : StatusFlags) (of af : Bool) (c : Nat) (v : Addr) :
    (shlSpec f of af c v).1 = v <<< c := rfl

theorem bitEnter (h : Chosen y s u 0x203668 z)
    (base : poolBase (scratch y s) = 0x100000000) :
    SCert 5 z (BitCursor y s u 0 0x203680) := by
  have rd : memLoad z.ram 0x20d000#64 64 = 0x100000000#64 := by rw [h.ram]; exact base
  apply SCert.atPc h.ip
  s_step ip203668 with [h.si]
  s_step ip20366b with [shiftResult]
  s_step ip20366f with [Direct.Form.addLoad64,rd]
  · exact records_inside (by decide) (by decide)
  s_step ip203676 with []
  s_step ip203678 with []
  refine .done ⟨h.move rfl rfl ?_,?_,?_⟩
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp [bump]
  · simp [page,bump]

theorem shiftIndex (hk : k < 64) : (bump k).toNat % 64 = k := by
  rw [bump,addr_nat (by omega),Nat.mod_eq_of_lt hk]

theorem bitMask (h : BitCursor y s u k 0x203680 z) (hk : k < 64) :
    SCert 2 z (fun t => BitCursor y s u k 0x203689 t ∧ t.regs[9] = 1#64 <<< k) := by
  apply SCert.atPc h.ip
  s_step ip203680 with []
  s_step ip203686 with [h.cx,shiftResult]
  refine .done ⟨⟨h.toChosen.move rfl rfl ?_,?_,?_⟩,?_⟩
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simpa using h.cx
  · simpa using h.di
  · simp only [Vector.getElem_set,↓reduceIte,shiftIndex hk]

theorem btBranch (hk : k < 64) (f : StatusFlags) (q : Nat → Bool) (v : Addr) :
    condHolds 3 (btSpec q f v (bump k)) = !v.getLsbD k := by
  change (!v.getLsbD ((bump k).toNat % 64)) = _
  rw [bump,addr_nat (by omega),Nat.mod_eq_of_lt hk]

theorem bitBranch (h : BitCursor y s u k 0x203689 z) (mask : z.regs[9] = 1#64 <<< k)
    (hk : k < 64) :
    SCert 2 z (fun t => BitCursor y s u k
      (if (scanWord y s u).getLsbD k then 0x20368f else 0x2036c0) t ∧
      t.regs[9] = 1#64 <<< k) := by
  apply SCert.atPc h.ip
  s_step ip203689 with [Direct.ColdGuardWrite.bitTest,h.cx,h.word]
  refine Rules.jcc ip20368d 0x2036c0 0x20368f (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,btBranch hk]
  refine .done ⟨⟨h.toChosen.move ?_ rfl (KeepsRegs.refl _ _),h.cx,h.di⟩,mask⟩
  have swap (b : Bool) : (if !b then (0x2036c0 : Addr) else 0x20368f) =
      (if b then 0x20368f else 0x2036c0) := by cases b <;> rfl
  exact swap ((scanWord y s u).getLsbD k)

theorem pageNext (j k : Nat) : page j k + 4096#64 = page j (k+1) := by
  unfold page
  rw [BitVec.add_assoc,Nat.mul_succ]
  exact congrArg (_ + ·) (bump_add (4096*k) 4096)

theorem bitAdvance (h : BitCursor y s u k 0x20368f z) (hk : k+1 < 64) :
    SCert 4 z (BitCursor y s u (k+1) 0x203680) := by
  apply SCert.atPc h.ip
  s_step ip20368f with [h.cx,bump_next]
  s_step ip203692 with [h.di,pageNext]
  s_step ip203699 with [bump_next]
  refine Rules.jcc ip20369d 0x203680 0x20369f (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine .done ⟨h.toChosen.move ?_ rfl ?_,?_,?_⟩
  · exact (bump_branch (k+1) (Nat.le_of_lt hk) (by decide) 0x203680 0x20369f).trans
      (ite_eq_right (Nat.ne_of_lt hk))
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp
  · first | (simp; done) | simpa using pageNext (scanIdx y s u) k

theorem usedBits (h : BitCursor y s u 0 0x203680 z) (hk : k < 64)
    (used : ∀ v, v < k → (scanWord y s u).getLsbD v = true) :
    SCert (8*k) z (BitCursor y s u k 0x203680) := by
  induction k with
  | zero => exact .done h
  | succ k ih =>
    rw [Nat.mul_succ]
    refine (ih (by omega) (fun v hv => used v (by omega))).bind ?_
    intro t ht
    refine (bitMask ht (by omega)).bind (m := 6) ?_
    rintro a ⟨ha,mask⟩
    have step := bitBranch ha mask (by omega)
    rw [ite_eq_left (used k (by omega))] at step
    exact step.bind (m := 4) fun _ b => bitAdvance b.1 hk

theorem freeBit (h : Chosen y s u 0x203668 z)
    (base : poolBase (scratch y s) = 0x100000000) (hk : k < 64)
    (used : ∀ v, v < k → (scanWord y s u).getLsbD v = true)
    (free : (scanWord y s u).getLsbD k = false) :
    SCert (5+(8*k+4)) z (fun t => BitCursor y s u k 0x2036c0 t ∧ t.regs[9] = 1#64 <<< k) := by
  refine (bitEnter h base).bind fun _ a => ?_
  refine (usedBits a hk used).bind (m := 4) fun _ b => ?_
  refine (bitMask b hk).bind (m := 2) ?_
  rintro t ⟨c,mask⟩
  have step := bitBranch c mask hk
  rw [ite_eq_right (by simp [free])] at step
  exact step

theorem freePage (st : ColdGuardWrite.State w (scratch y s))
    (hu : u < poolWords) (hk : k < 64) (free : (scanWord y s u).getLsbD k = false) :
    keyPages w ≤ 64*scanIdx y s u + k ∧
    PoolSpan w (kva (page (scanIdx y s u) k)) (page (scanIdx y s u) k) 4096 := by
  have hint : (hintOf y s).toNat < poolWords := st.boot.fs.hint.resolve_right (by decide)
  have reserved := reserved_of_secret st.boot.key
  have clear : (memLoad (scratch y s) (Allocation.bitmap (scanIdx y s u)) 64).getLsbD k = false := by
    rw [Allocation.bitmap_addr]
    exact free
  exact ⟨reserved.free hk clear,reserved.zero_page (wordIdx_lt hint hu) hk clear⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
