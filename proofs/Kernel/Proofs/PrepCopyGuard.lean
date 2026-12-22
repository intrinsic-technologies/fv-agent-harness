import Kernel.Proofs.PrepCopyBus
import Kernel.Proofs.ColdGuardSlotRules

namespace Kernel.Proofs.Direct.PrepCopy.Bus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open NicExec (GuardCert SafeJournal)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {s ret d a : Addr} {n i : Nat} {x y : View}

macro "copy_guard_entry " h:term:max " with " off:term:max : tactic => `(tactic|
  (guard_step ip206e60 with [$off]
   · exact ($h).low
   guard_step ip206e61 with []
   guard_step ip206e64 with []
   guard_step ip206e67 with [($h).arg,($h).len]
   refine GuardCert.jcc ip206e6a 0x206e80 0x206e6c
     (by decide +kernel) (by decide) (by decide) rfl ?_
   all_goals try direct_normalize))

theorem entryGuard (h : Caller s ret d a n x) (hs : 0x62a9dc ≤ s.toNat) :
    GuardCert (5+setup n) x (Invariant x s d a n 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  have stackBound := h.low.1
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have init := Progress.start x.ram s d a x.regs[5] n false h.spill
  by_cases he : n = 0
  · subst n
    change GuardCert 5 _ _
    apply GuardCert.atPc h.pc
    copy_guard_entry h with off
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,_,sp,bp,_⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.area he).1
    have ne := bump_ne (by omega) he
    rw [setup,ite_eq_right he]
    apply GuardCert.atPc h.pc
    copy_guard_entry h with off
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    guard_step ip206e6c with []
    guard_step ip206e6e with [Form.nop2]
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,_,sp,bp,_⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem loadGuard {m : Nat} {Q : View → Prop} (h : Caller s ret d a n x) (hi : i < n)
    (l : Invariant x s d a n i y)
    (cont : GuardCert m ⟨0x206e74,Vector.set y.regs 7 ((memLoad y.ram (a+bump i) 8).setWidth 64),
      y.flags,y.ram⟩ Q) : GuardCert (m+1) y Q := by
  have pc : y.pc = 0x206e70 := l.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have arg : y.regs[6] = a := (l.regs 6 (by decide) (by decide)).trans h.src
  have idx : y.regs[1] = bump i := l.idx.trans (ite_eq_right (by omega))
  apply GuardCert.atPc pc
  have rd : Inside Inputs (a+bump i) 1 := (h.input (by omega)).sub i 1 hi
  guard_step ip206e70 with [Form.read8,arg,idx]
  · exact rd
  exact cont

theorem cycleGuard (h : Caller s ret d a n x) (high : 0x62a9dc ≤ d.toNat) (hi : i < n)
    (l : Invariant x s d a n i y) : GuardCert 5 y (Invariant x s d a n (i+1)) := by
  have idx : y.regs[1] = bump i := l.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := l.len
  have area := h.area (by omega)
  have write : Inside Workspace (d+bump i) 1 := area.sub i 1 hi
  have bound := area.1
  obtain ⟨hd,ha,disj⟩ := h.buffers (by omega)
  have ord : Ordered false d a n := by simp only [Ordered,Bool.false_eq_true,ite_false]; omega
  have st := l.mem.step hd ha ord hi (i := i) rfl
  have pos : (d+bump i).toNat = d.toNat + i := addr_sum _ _ (by omega)
  apply loadGuard h hi l
  refine GuardCert.issue ip206e74 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.store8X,l.ptr,idx]
  · exact write
  · apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  guard_step ip206e78 with [idx,bump_next]
  guard_step ip206e7b with [Form.cmp64,len,bump_next]
  refine GuardCert.jcc ip206e7e 0x206e70 0x206e80
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact forward_branch _ _ hi (by omega)
  · simp [l.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [len]
  · simp [l.sp]
  · intro j hj keep
    have nc : 1 ≠ j := fun e => keep (by simp [e])
    have di : 7 ≠ j := fun e => keep (by simp [e])
    simp [nc,di]
    exact l.regs j hj keep
  · exact st

theorem restoreGuard (h : Caller s ret d a n x) (l : Invariant x s d a n n y) :
    GuardCert 2 y (Post s ret d a n x) := by
  obtain ⟨old,get⟩ := readback h.stack h.disjoint h.fetch l
  have top : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have second : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : y.pc = 0x206e80 := l.pc.trans (by simp [next])
  apply GuardCert.atPc pc
  guard_step ip206e80 with []
  · rw [l.sp]; exact top
  refine GuardCert.retTo ip206e81 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.sp] using second
  · simpa [View.sp,View.reg,l.sp] using get
  apply GuardCert.done
  simpa [View.put,View.sp,View.reg] using finish (ret := ret) l (by have := h.stack.1; omega) old

theorem memcpyGuard (h : Caller s ret d a n x)
    (hs : 0x62a9dc ≤ s.toNat) (hd : 0x62a9dc ≤ d.toNat) :
    GuardCert (cost n) x (Post s ret d a n x) :=
  (entryGuard h hs).bind fun _ start =>
    (GuardCert.iterate (Invariant x s d a n) (fun hi => cycleGuard h hd hi)
      n (Nat.zero_add n) start).bind fun _ done => restoreGuard h done

end Kernel.Proofs.Direct.PrepCopy.Bus
