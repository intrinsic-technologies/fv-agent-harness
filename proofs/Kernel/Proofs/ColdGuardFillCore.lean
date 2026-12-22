import Kernel.Proofs.Fill
import Kernel.Proofs.ZeroPage
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.ColdGuard
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure OffMac (a : Addr) (n : Nat) : Prop where
  mac : Separate a n 0x62a9c6 6
  flag : Separate a n 0x62a9d8 4

theorem OffMac.sub {a : Addr} {len : Nat} (h : OffMac a len) (off n : Nat)
    (pos : 0 < n) (fit : off+n ≤ len) : OffMac (a + BitVec.ofNat 64 off) n := by
  obtain ⟨mac,flag⟩ := h
  unfold Separate at mac flag
  constructor <;> unfold Separate <;> rw [addr_sum _ _ (by omega)] <;> omega

theorem OffMac.store {a : Addr} {n : Nat} (v : BitVec n) (h : OffMac a (n/8)) :
    SafeJournal (Write.store a v).journal :=
  SafeJournal.store h.mac h.flag

namespace Fill
open Kernel.Proofs.Direct.Fill
variable {s ret a : Addr} {n i : Nat} {x y : View}

theorem cycle (safe : Inside Workspace a n) (dest : OffMac a n) (hi : i < n)
    (h : Loop x s a n i y) : GuardCert 4 y (Loop x s a n (i+1)) := by
  have pc : y.pc = 0x206f00 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have bound := safe.1
  have index : y.regs[1] = bump i := h.index.trans (ite_eq_right (by omega))
  have src := h.regs 6 (by decide) (by decide)
  have write : Inside Workspace (a+bump i) 1 := safe.sub i 1 hi
  apply GuardCert.atPc pc
  refine GuardCert.issue ip206f00 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_regs [Form.store8X,h.ptr,index,h.len,src,bump_next]
  · exact write
  · exact (dest.sub i 1 (by decide) hi).store _
  guard_step ip206f04 with [h.ptr,index,h.len,src,bump_next]
  guard_step ip206f07 with [Form.cmp64,h.ptr,index,h.len,src,bump_next]
  refine GuardCert.jcc ip206f0a 0x206f00 0x206f0c (by decide +kernel) (by decide)
    (by decide) rfl ?_
  direct_normalize
  apply GuardCert.done
  obtain ⟨f,eq⟩ := h.flags
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by omega,?_,?_⟩
  · exact reversed hi (by omega)
  · simp [h.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [h.len]
  · simp [h.sp]
  · intro j hj keep
    have ne : 1 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact h.regs j hj keep
  · rw [eq,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro _
    rw [eq,Form.overwrite]
  · exact extend (a := a) (f := fun _ => value x) (i := i) (by omega) h.filled
  · have addr : (a+bump i).toNat = a.toNat + i := addr_sum _ _ (by omega)
    exact Frame.afterWrite _ (a+bump i) (value x).toBitVec h.frame (by omega)
      fun _ out lo up => out (by unfold Window; omega)

theorem entry (h : Caller s ret a n x) (stack : OffMac s 8) :
    GuardCert (5+setup n) x (Loop x s a n 0) := by
  have off : x.regs[4] - 8#64 = s := h.saved
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ h.low
  have log : SafeJournal (Write.store (x.regs[4]-8#64) x.regs[5]).journal := by
    rw [off]
    exact stack.store _
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  by_cases he : n = 0
  · subst n
    change GuardCert 5 _ _
    apply GuardCert.atPc h.pc
    refine GuardCert.issue ip206ef0 rfl safe (fun _ => log) (fun _ => ?_)
    direct_normalize
    guard_step ip206ef1 with []
    guard_step ip206ef4 with []
    guard_step ip206ef7 with [off,h.arg,h.len]
    refine GuardCert.jcc ip206efa 0x206f0c 0x206efc (by decide +kernel) (by decide)
      (by decide) rfl ?_
    direct_normalize
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun _ => ⟨_,rfl⟩,fun _ hi => by omega,Frame.refl _⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,sp,bp⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.area he).1
    have ne : bump n ≠ 0 := by
      intro eq
      have t := congrArg BitVec.toNat eq
      rw [bump,addr_nat (by omega)] at t
      change n = 0 at t
      omega
    rw [setup,ite_eq_right he]
    apply GuardCert.atPc h.pc
    refine GuardCert.issue ip206ef0 rfl safe (fun _ => log) (fun _ => ?_)
    direct_normalize
    guard_step ip206ef1 with []
    guard_step ip206ef4 with []
    guard_step ip206ef7 with [off,h.arg,h.len]
    refine GuardCert.jcc ip206efa 0x206f0c 0x206efc (by decide +kernel) (by decide)
      (by decide) rfl ?_
    direct_normalize
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    refine GuardCert.issue ip206efc rfl trivial (fun _ => .nil) (fun _ => ?_)
    direct_normalize
    guard_step ip206efe with [Form.nop2]
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun e => False.elim (he e),
      fun _ hi => by omega,Frame.refl _⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,sp,bp⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

end Fill

namespace ZeroPage
open Kernel.Proofs.Direct.ZeroPage
variable {s ret a : Addr} {i : Nat} {x y : View}

theorem cycle (safe : Inside Workspace a 4096) (dest : OffMac a 4096)
    (hi : i < 512)
    (h : Loop a x i y) : GuardCert 4 y (Loop a x (i+1)) := by
  have pc : y.pc = 0x206f70 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have bounds := safe.1
  have area : Inside Workspace (offset a i) 8 := safe.sub _ _ (by omega)
  have write : Inside Workspace (a + BitVec.ofNat 64 (8*i)) 8 := area
  apply GuardCert.atPc pc
  refine GuardCert.issue ip206f70 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_normalize
  · simp only [h.arg,h.index,scaled]; exact write
  · simp only [h.arg,h.index,scaled]
    exact (dest.sub (8*i) 8 (by decide) (by omega)).store _
  guard_step ip206f78 with [h.index,bump_next]
  guard_step ip206f7b with [h.index,bump_next]
  refine GuardCert.jcc ip206f82 0x206f70 0x206f84 (by decide +kernel) (by decide)
    (by decide) rfl ?_
  direct_normalize
  apply GuardCert.done
  simp only [h.arg,scaled]
  obtain ⟨f,fl⟩ := h.flags
  have addr : (offset a i).toNat = a.toNat + 8*i := addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206f70 0x206f84
  · simp [h.arg]
  · simp
  · intro j hj ne
    have hj' : 1 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact h.regs j hj ne
  · rw [fl,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro e
    rw [fl,Form.overwrite,e]
    rfl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (offset a j).toNat = a.toNat + 8*j := addr_sum _ _ (by omega)
      exact (h.filled j lt).past (offset a i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (offset a i) 0#64 h.outside (by omega)
      fun _ out lo up => out (by unfold Window; omega)

theorem entry (pc : x.pc = 0x206f40) (arg : x.regs[7] = a)
    (safe : Inside Workspace a 4096) (stack : Inside Workspace (x.regs[4]-8) 8)
    (journal : OffMac (x.regs[4]-8) 8) :
    GuardCert 10 x (Entered x a) := by
  have low : a.toNat < 2^32 := by have := safe.1; omega
  have choose : a >>> 32 = 0 := Form.high_zero _ low
  apply GuardCert.atPc pc
  refine GuardCert.issue ip206f40 rfl stack (fun _ => journal.store x.regs[5]) (fun _ => ?_)
  direct_normalize
  guard_step ip206f41 with []
  guard_step ip206f44 with []
  guard_step ip206f47 with [arg,choose]
  guard_step ip206f4b with [arg,choose]
  guard_step ip206f55 with [arg,choose]
  guard_step ip206f58 with [arg,choose]
  guard_step ip206f5b with [arg,choose]
  refine GuardCert.issue ip206f5f rfl trivial (fun _ => .nil) (fun _ => ?_)
  direct_normalize
  refine GuardCert.issue ip206f61 rfl trivial (fun _ => .nil) (fun _ => ?_)
  direct_normalize
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp; rfl
  · simp [Form.xor_self]
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  · exact ⟨_,rfl⟩

end ZeroPage
end Kernel.Proofs.Direct.ColdGuard
