import Kernel.Proofs.ProcRecoveryCount
import Kernel.Proofs.ProcRecoveryTableArgs
import Kernel.Proofs.ProcRecoverySrcBoot
import Kernel.Proofs.ProcRecoveryPresent

namespace Kernel.Proofs.Direct.ProcRecovery.Table
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev clobbered := [0,1,2,4,6,7,8,9,10,11,14]
def startOff (m : Ram) := memLoad m 0x6295a0 64
def length (m : Ram) := 56 * (Count.value m).toNat

structure Prepared (s src : Addr) (x y : View) : Prop where
  caller : Source.Caller s src (startOff x.ram) (length x.ram) y
  count : y.regs[14] = (Count.value x.ram).setWidth 64
  regs : KeepsRegs clobbered x.regs y.regs
  frame : Frame (keep s) x.ram y.ram

variable {s src : Addr} {x y z : View}

theorem start (h : Stack s x) (desc : Descriptor s src)
    (pc : x.pc = 0x205ff6) (arg : x.regs[15] = src)
    (lo : 1 ≤ (Count.value x.ram).toNat) (hi : (Count.value x.ram).toNat ≤ 16) :
    Cert 17 x (Prepared s src x) := by
  have ok := (Count.accepted_iff _).mpr ⟨lo,hi⟩
  refine (Count.run pc).bind (m := 13) fun a c => ?_
  have sa : Stack s a :=
    ⟨(c.regs 4 (by decide) (by decide)).trans h.sp,h.low,h.high⟩
  have ip : a.pc = 0x20600c := by simp [c.pc,ok]
  refine (offset sa ip).bind (m := 6) fun b r => ?_
  have sb : Stack s b := ⟨r.sp,h.low,h.high⟩
  have r15 := (r.regs 15 (by decide) (by decide)).trans
    ((c.regs 15 (by decide) (by decide)).trans arg)
  have r14 := (r.regs 14 (by decide) (by decide)).trans c.count
  have ax : b.regs[0] = startOff x.ram := by rw [r.result,c.mem]; rfl
  refine (args sb desc r.pc r15 r14 ax lo hi).weaken fun y call =>
    ⟨call.caller,(call.regs 14 (by decide) (by decide)).trans r14,?_,?_⟩
  · refine KeepsRegs.trans (c.regs.mono ?_) (KeepsRegs.trans (r.regs.mono ?_)
      (call.regs.mono ?_)) <;> intro j hj <;> simp at hj <;> simp [clobbered] <;> grind
  · rw [← c.mem]
    exact r.frame.trans (call.frame sb)

theorem afterRead (h : Stack s x) (pc : x.pc = 0x20602d) (ok : x.regs[0] = 0) :
    Cert 9 x (Fetch s 0x206040 0x629598 x) := by
  refine (test pc).bind (m := 7) fun y t => ?_
  have ip : y.pc = 0x206036 := by simp [t.pc,ok]
  have sy : Stack s y := ⟨by rw [t.regs]; exact h.sp,h.low,h.high⟩
  refine (entry sy ip).weaken fun z r => ⟨r.pc,r.sp,?_,?_,?_⟩
  · rw [r.result,t.mem]
  · rw [← t.regs]; exact r.regs
  · rw [← t.mem]; exact r.frame

def outside (s p : Addr) :=
  ¬ Window 0x6295c0 896 p ∧ ¬ Window (s.toNat-104) 136 p

theorem keep_outside (h : Stack s x) (p : Addr) (hp : outside s p) : keep s p := by
  have := h.low
  unfold outside Window at hp
  unfold keep Window
  omega

theorem copy_outside (h : Stack s x) {n : Nat} (hn : n ≤ 896)
    (p : Addr) (hp : outside s p) : Source.outside s n p := by
  have := h.low
  have base : elfPhdrsAddr.toNat = 0x6295c0 := rfl
  unfold outside Window at hp
  unfold Source.outside Window
  omega

theorem Prepared.source {w : Kernel.Spec.World.InitialWorld} {r : RoleLoader.Role}
    (u : Prepared s src x y) (d : Source.Module w r src x.ram) :
    Source.Module w r src y.ram := by
  have := u.caller.low
  have := u.caller.afterSp
  have := u.caller.fits
  refine d.frame (u.frame.mono ?_) (u.frame.mono ?_) (by omega) (by omega)
  · intro p a
    have region := RoleLoader.region_area r p a
    unfold RoleLoader.Area at region
    unfold keep Window
    omega
  · intro p a
    unfold Window at a
    unfold keep Window
    omega

end Kernel.Proofs.Direct.ProcRecovery.Table
