import Kernel.Proofs.BorrowFormsPollRead

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t ret value : Addr} {x y z : View} {m n : Ram}

def bytes (x : View) := count x <<< 3

structure Fetch (i : Fin 16) (t ret : Addr) (x y : View) : Prop where
  req : UserCopy.Bulk.Request x.ram false i (buffer x) (bytes x) (t-424) 0x2086cb y
  kernel : y.regs[6] = t-344
  bx : y.regs[3] = buffer x
  bp : y.regs[5] = t-8
  r12 : y.regs[12] = timeout x
  r13 : y.regs[13] = count x
  r14 : y.regs[14] = x.regs[7]
  r15 : y.regs[15] = bytes x
  words : Direct.UserCopy.Words (t-48) ret x y.ram
  frame : Frame (offStack t) x.ram y.ram

theorem pushed_frame (st : Stack t) (sp : x.regs[4] = t) :
    Frame (offStack t) x.ram (SysTransition.pushed x) := by
  have lo := st.lo
  have hi := st.hi
  have minus : (t-8).toNat = t.toNat - 8 := st.down 8 (by decide)
  rw [SysTransition.pushed,sp]
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp
  unfold offStack Window at hp
  omega

theorem original_words (h : Direct.UserCopy.Words (t-48) ret y m)
    (keep : KeepsRegs [0,1,2,6,8,9] x.regs y.regs) :
    Direct.UserCopy.Words (t-48) ret x m :=
  ⟨h.bx.trans (keep 3 (by decide) (by decide)),
   h.r12.trans (keep 12 (by decide) (by decide)),h.r13.trans (keep 13 (by decide) (by decide)),
   h.r14.trans (keep 14 (by decide) (by decide)),h.r15.trans (keep 15 (by decide) (by decide)),
   h.bp.trans (keep 5 (by decide) (by decide)),h.target⟩

theorem ip2086cb : Site 0x2086cb (Form.move 0x48 0xc1) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2086ce : Site 0x2086ce (Form.signed32 0x48 0xc0 0xfffffff2) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086d5 : Site 0x2086d5 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2086d8 : Site 0x2086d8 (Form.jcc32 5 0x1d6) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

structure ReadStatus (x y : View) : Prop where
  pc : y.pc = if x.regs[0] = 0 then 0x2086de else 0x2088b4
  ax : y.regs[0] = Direct.UserCopy.Leaf.fault
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem read_status (ip : x.pc = 0x2086cb) : Cert 4 x (ReadStatus x) := by
  apply Cert.atPc ip
  slot_step ip2086cb with []
  slot_step ip2086ce with []
  slot_step ip2086d5 with []
  refine Cert.jcc32 ip2086d8 0x2088b4 0x2086de (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    change (if condHolds 5#4 (testSpec _ x.regs[0] x.regs[0]) then
      (0x2088b4 : Addr) else 0x2086de) = _
    rw [Direct.UserCopy.Bulk.test_ne]
    by_cases eq : x.regs[0] = 0#64 <;> simp [eq]
  · rw [Vector.getElem_set_self]
    rfl
  · intro j hj k
    simp at k
    simp [Ne.symm k.1,Ne.symm k.2]

theorem Stack.scratch (st : Stack t) (p : Addr)
    (h : Direct.UserCopy.Bulk.scratch (t-424) p) :
    t.toNat - 440 ≤ p.toNat ∧ p.toNat < t.toNat - 352 := by
  unfold Direct.UserCopy.Bulk.scratch Window at h
  rw [st.shift440] at h
  have := st.lo
  omega

structure Returned (t ret result : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = t+8
  ax : y.regs[0] = result
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]

structure ReadFault (t ret : Addr) (x y : View) : Prop
    extends Returned t ret Direct.UserCopy.Leaf.fault x y where
  frame : Frame (offStack t) x.ram y.ram

theorem Fetch.fault (h : Fetch i t ret x y) (st : Stack t) (low : ret.toNat < 2^30)
    (bad : Direct.UserCopy.Bulk.Post (fun _ => False) (t-424) 0x2086cb
      Direct.UserCopy.Leaf.fault y z) : Cert 12 z (ReadFault t ret x) := by
  apply (read_status bad.pc).bind (m := 8)
  intro u p
  have hp : u.pc = 0x2088b4 := by rw [p.pc,bad.result,ite_eq_right (by decide)]
  have sp : u.regs[4] = t-344 := by
    rw [p.keep 4 (by decide) (by decide),bad.sp]
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have words : Direct.UserCopy.Words (t-48) ret x u.ram := by
    rw [p.ram]
    apply UserCopy.Words.frame h.words st.saves
    apply bad.frame.mono
    intro a ha
    refine ⟨fun hl => ?_,by simp⟩
    have := st.scratch a hl
    unfold Window at ha
    rw [st.shift48] at ha
    omega
  apply (restore st low hp sp words).weaken
  intro v q
  refine ⟨⟨q.pc,q.sp,q.ax.trans p.ax,q.bx,q.bp,q.r12,q.r13,q.r14,q.r15⟩,?_⟩
  rw [q.ram,p.ram]
  apply h.frame.trans
  apply bad.frame.mono
  intro a ha
  refine ⟨fun hl => ?_,by simp⟩
  have := st.scratch a hl
  have := st.lo
  unfold offStack Window at ha
  omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
