import Kernel.Proofs.PrepCopyGuard
import Kernel.Proofs.ColdGuardFill
import Kernel.Proofs.RoleLoaderReset

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
open ColdGuard (OffMac)
open PrepCopy (Ordered forward_branch)
open PrepCopy.Bus
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret d a : Addr} {n i : Nat} {x y : View}

theorem copy_cycle (h : Caller s ret d a n x) (off : OffMac d n) (hi : i < n)
    (l : PrepCopy.Bus.Invariant x s d a n i y) : GuardCert 5 y (PrepCopy.Bus.Invariant x s d a n (i+1)) := by
  have idx : y.regs[1] = bump i := l.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := l.len
  have area := h.area (by omega)
  have write : Inside Workspace (d+bump i) 1 := area.sub i 1 hi
  have bound := area.1
  obtain ⟨hd,ha,disj⟩ := h.buffers (by omega)
  have ord : Ordered false d a n := by simp only [Ordered,Bool.false_eq_true,ite_false]; omega
  have st := l.mem.step hd ha ord hi (i := i) rfl
  apply loadGuard h hi l
  refine GuardCert.issue ip206e74 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals direct_regs [Form.store8X,l.ptr,idx]
  · exact write
  · exact (off.sub i 1 (by decide) hi).store _
  guard_step ip206e78 with [idx,bump_next]
  guard_step ip206e7b with [Form.cmp64,len,bump_next]
  refine GuardCert.jcc ip206e7e 0x206e70 0x206e80
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,st⟩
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

theorem memcpy (h : Caller s ret d a n x) (hs : 0x62a9dc ≤ s.toNat) (off : OffMac d n) :
    GuardCert (PrepCopy.Bus.cost n) x (PrepCopy.Bus.Post s ret d a n x) :=
  (entryGuard h hs).bind fun _ start =>
    (GuardCert.iterate (PrepCopy.Bus.Invariant x s d a n) (fun hi => copy_cycle h off hi)
      n (Nat.zero_add n) start).bind fun _ done => restoreGuard h done

theorem proc_off (slot : Fin 16) : OffMac (proc slot) 912 := by
  have := proc_nat slot
  constructor <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

theorem fx_copy {slot : Fin 16} (h : Caller s ret (proc slot) 0x20c040 512 x)
    (stack : Scratch s) :
    GuardCert (PrepCopy.Bus.cost 512) x (PrepCopy.Bus.Post s ret (proc slot) 0x20c040 512 x) := by
  have lo := stack.lo
  refine memcpy h (by omega) ?_
  have := proc_nat slot
  constructor <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

end Kernel.Proofs.Direct.RoleLoader.Journal
