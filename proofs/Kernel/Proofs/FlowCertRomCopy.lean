import Kernel.Proofs.FlowCertHostStores
import Kernel.Proofs.FlowCertGuardBridge
import Kernel.Proofs.FlowCertGuardOps
import Kernel.Proofs.PrepCopyBus

namespace Kernel.Proofs.Direct.FlowCert.RomCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open PrepCopy
open PrepCopy.Bus (setup cost ip206e60 ip206e61 ip206e64 ip206e67 ip206e6a
  ip206e6c ip206e6e ip206e70 ip206e78 ip206e7b ip206e7e ip206e80 ip206e81)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

structure Caller (s ret d a : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206e60
  sp : x.regs[4] = s+8
  arg : x.regs[7] = d
  src : x.regs[6] = a
  len : x.regs[2] = bump n
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret
  high : 0x62a9dc ≤ s.toNat
  input : Inside inRO a n
  area : n ≠ 0 → Inside Dma d n
  spill : n ≠ 0 → Separate s 8 a n
  disjoint : n ≠ 0 → Separate s 16 d n
  buffers : n ≠ 0 → Separate d n a n

abbrev Post (s ret d a : Addr) (n : Nat) (x y : View) := PrepCopy.Post s ret d d a n x y
abbrev Invariant (x : View) (s d a : Addr) (n : Nat) := Loop x s d d a n false 0x206e70 0x206e80

variable {s ret dst d a : Addr} {n i : Nat} {x y : View}

theorem Caller.low (h : Caller s ret d a n x) : Inside Workspace s 8 :=
  ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩

theorem entry (pc : x.pc = 0x206e60) (sp : x.regs[4] = s+8)
    (arg : x.regs[7] = dst) (len : x.regs[2] = bump n)
    (area : Inside Workspace s 8) (spill : n ≠ 0 → Separate s 8 a n)
    (bound : n < 2^64) (high : 0x62a9dc ≤ s.toNat) :
    NicExec.GuardCert (5+setup n) x (Loop x s dst d a n false 0x206e70 0x206e80 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [sp]; exact BitVec.add_sub_cancel s 8
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ area
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have init := Progress.start x.ram s d a x.regs[5] n false spill
  by_cases he : n = 0
  · subst n
    change NicExec.GuardCert 5 _ _
    apply NicExec.GuardCert.atPc pc
    refine NicExec.GuardCert.issue ip206e60 rfl ?_ (fun _ => ?_) (fun _ => ?_)
    all_goals try direct_normalize
    · exact safe
    · rw [off]
      have := area.1
      apply NicExec.SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
    refine NicExec.GuardCert.issue ip206e61 rfl ?_ (fun _ => .nil) (fun _ => ?_)
    all_goals try direct_normalize
    refine NicExec.GuardCert.issue ip206e64 rfl ?_ (fun _ => .nil) (fun _ => ?_)
    all_goals try direct_normalize
    guard_step ip206e67 with [off,arg,len]
    refine NicExec.GuardCert.jcc ip206e6a 0x206e80 0x206e6c (by decide) rfl (by decide) rfl ?_
    all_goals try direct_normalize
    apply NicExec.GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,_,sp,bp,_⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have ne := bump_ne bound he
    rw [setup,ite_eq_right he]
    apply NicExec.GuardCert.atPc pc
    refine NicExec.GuardCert.issue ip206e60 rfl ?_ (fun _ => ?_) (fun _ => ?_)
    all_goals try direct_normalize
    · exact safe
    · rw [off]
      have := area.1
      apply NicExec.SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
    refine NicExec.GuardCert.issue ip206e61 rfl ?_ (fun _ => .nil) (fun _ => ?_)
    all_goals try direct_normalize
    refine NicExec.GuardCert.issue ip206e64 rfl ?_ (fun _ => .nil) (fun _ => ?_)
    all_goals try direct_normalize
    guard_step ip206e67 with [off,arg,len]
    refine NicExec.GuardCert.jcc ip206e6a 0x206e80 0x206e6c (by decide) rfl (by decide) rfl ?_
    all_goals try direct_normalize
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    refine NicExec.GuardCert.issue ip206e6c rfl ?_ (fun _ => .nil) (fun _ => ?_)
    all_goals try direct_normalize
    refine NicExec.GuardCert.issue ip206e6e rfl ?_ (fun _ => .nil) (fun _ => ?_)
    all_goals try direct_regs [Form.nop2]
    apply NicExec.GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,_,sp,bp,_⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem load {m : Nat} {Q : View → Prop} (h : Caller s ret d a n x) (hi : i < n)
    (l : Invariant x s d a n i y)
    (cont : GuardPath m ⟨0x206e74,Vector.set y.regs 7 ((memLoad y.ram (a+bump i) 8).setWidth 64),
      y.flags,y.ram⟩ Q) : GuardPath (m+1) y Q := by
  have pc : y.pc = 0x206e70 := l.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have arg : y.regs[6] = a := (l.regs 6 (by decide) (by decide)).trans h.src
  have idx : y.regs[1] = bump i := l.idx.trans (ite_eq_right (by omega))
  apply GuardPath.atPc pc
  have rd : Inside inRO (a+bump i) 1 := h.input.sub i 1 hi
  path_reg ip206e70 with [Form.read8,arg,idx]
  · exact rd.mono (fun _ => Inputs.rom)
  exact cont

theorem cycle (h : Caller s ret d a n x) (hi : i < n)
    (l : Invariant x s d a n i y) : GuardPath 5 y (Invariant x s d a n (i+1)) := by
  have idx : y.regs[1] = bump i := l.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := l.len
  have area := h.area (by omega)
  have write : Inside Dma (d+bump i) 1 := area.sub i 1 hi
  have bound := area.1
  obtain ⟨hd,ha,disj⟩ := h.buffers (by omega)
  have ord : Ordered false d a n := by simp only [Ordered,Bool.false_eq_true,ite_false]; omega
  have st := l.mem.step hd ha ord hi (i := i) rfl
  apply load h hi l
  refine GuardPath.issue (.inr dma206e74) rfl ?_ (fun _ => ?_)
  all_goals try direct_regs [NetRun.dma8X,Form.store8X,l.ptr,idx]
  · exact write
  path_reg ip206e78 with [idx,bump_next]
  path_reg ip206e7b with [Form.cmp64,len,bump_next]
  path_branch ip206e7e to 0x206e70 else 0x206e80
  apply GuardPath.done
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

theorem restore (stack : Inside Workspace s 16) (target : ret.toNat < 2^30)
    (disjoint : n ≠ 0 → Separate s 16 d n) (fetch : memLoad x.ram (s+8) 64 = ret)
    (l : Loop x s dst d a n false 0x206e70 0x206e80 n y) :
    NicExec.GuardCert 2 y (fun z => PrepCopy.Post s ret dst d a n x z ∧ z.regs[2] = bump n ∧ z.ram = y.ram) := by
  obtain ⟨old,get⟩ := readback stack disjoint fetch l
  have top : Inside Inputs s 8 :=
    ⟨by have := stack.1; omega,stack.2.1,fun p lo hi => .inl (stack.2.2 p lo (by omega))⟩
  have second : Inside Inputs (s+8) 8 := (stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : y.pc = 0x206e80 := l.pc.trans (by simp [next])
  apply NicExec.GuardCert.atPc pc
  refine NicExec.GuardCert.issue ip206e80 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [l.sp]; exact top
  refine guardReturn ip206e81 ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.sp] using second
  · simpa [View.sp,View.reg,l.sp] using get
  apply NicExec.GuardCert.done
  refine ⟨?_,?_,rfl⟩
  · simpa [View.put,View.sp,View.reg] using finish (ret := ret) l (by have := stack.1; omega) old
  · simpa [View.put] using l.len

theorem memcpy (h : Caller s ret d a n x) : GuardPath (cost n) x (Post s ret d a n x) := by
  have bound : n < 2^64 := by
    by_cases he : n = 0
    · omega
    · have := (h.area he).1
      omega
  exact (GuardPath.ofGuard (entry (d := d) h.pc h.sp h.arg h.len h.low h.spill bound h.high)).bind fun _ start =>
    (GuardPath.iterate (Invariant x s d a n) (fun hi => cycle h hi) n (Nat.zero_add n) start).bind
      fun _ done => (GuardPath.ofGuard (restore h.stack h.target h.disjoint h.fetch done)).weaken fun _ z => z.1

end Kernel.Proofs.Direct.FlowCert.RomCopy
