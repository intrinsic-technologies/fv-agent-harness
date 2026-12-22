import Harness.Proofs.VmMunmapBase
import Harness.Proofs.VmMunmapHugeCheck
import Harness.Proofs.HugeCapacity

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

open Kernel.Spec.PageTable

structure MunLarge (r : KernelRun) (k l : Nat) (root sp ret : Word) : Prop
    extends Walk r k l root 0x20bb16 (localStack sp) where
  ptr : R r l 4 = down sp 40
  words : Words (M r l) (down sp 32) (munWords r k ret)
  bx : R r l 3 = R r k 7
  si : R r l 6 = R r k 6
  size : R r l 14 = R r k 2

theorem munCapacity (o : Ordinary r) (h : MunReady r k l root 0x20bace sp ret)
    (room : Room sp 64) (di : R r k 7 = proc slot) (row : HugeData slot (M r k)) :
    Walk r k (l+21) root 0x20badc (localStack sp) ∧
    R r (l+21) 0 = num (hugeBytes slot) ∧ R r (l+21) 4 = down sp 40 ∧
    Words (M r (l+21)) (down sp 32) (munWords r k ret) ∧
    R r (l+21) 3 = R r k 7 ∧ R r (l+21) 15 = R r k 6 ∧ R r (l+21) 14 = R r k 2 := by
  have a : Put r l root 0x20bad1 14 (R r l 2) := put h.atEnd.bank
    (Channel.mov64RRStep o h.atEnd.dest 0x49 0xd6 (by decide) rfl bytes20bace)
  have b : Put r (l+1) root 0x20bad4 3 (R r (l+1) 7) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xfb (by decide) rfl bytes20bad1)
  have c : Put r (l+2) root 0x20bad7 15 (R r (l+2) 6) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x49 0xf7 (by decide) rfl bytes20bad4)
  have d : Push r (l+3) root 0x207830 (down sp 48) 0x20badc :=
    munCall o c.atEnd room (by rw [c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),h.ptr])
      0xffffbd54 bytes20bad7 (by decide)
  obtain ⟨stack,above⟩ := munCallStack room d.trail
  have mid := (a.trail.trans b.trail).trans c.trail
  have pre := (h.trail.after mid).trans stack
  have data := row.preserve (mem' := M r (l+4))
    (fun x hx => pre.byte x (.inl (by omega)) (by unfold localStack; omega))
  have arg : R r (l+4) 7 = proc slot := by
    rw [d.other 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),h.di,di]
  obtain ⟨e,save⟩ := user_huge_bytes o d.atEnd d.ptr d.top
    ((room.more 48 (by decide)).weaken (by decide)) (by decide) arg data
  have bottom := room.lo
  have pushed : (down (down sp 48) 8).toNat = sp.toNat - 56 := by
    exact (congrArg BitVec.toNat (downSub sp 48 8)).trans (room.downNat 56 (by decide))
  have tr : Trail r (l+4) (l+21) (localStack sp) :=
    e.trail.widen (by unfold area localStack; rw [pushed]; omega)
  have persist : Above (M r (l+21)) (M r (l+4)) (down sp 32) := by
    intro x lo hi
    apply e.trail.byte x (.inl hi)
    rw [room.downNat 32 (by decide)] at lo
    unfold area
    rw [pushed]
    omega
  have ws := ((h.words.above (Above.plain mid.below)).above above).above persist
  refine ⟨⟨e.atEnd,pre.trans tr⟩,e.answer,munPopPos e.rsp,ws,?_,?_,?_⟩
  · rw [save 3 (by decide) (by decide) (by decide) (by decide),d.other 3 (by decide),
      c.other 3 (by decide),b.val,a.other 7 (by decide),h.di]
  · rw [save 15 (by decide) (by decide) (by decide) (by decide),d.other 15 (by decide),
      c.val,b.other 6 (by decide),a.other 6 (by decide),h.si]
  · rw [save 14 (by decide) (by decide) (by decide) (by decide),d.other 14 (by decide),
      c.other 14 (by decide),b.other 14 (by decide),a.val,h.dx]

theorem munFallback (o : Ordinary r) (h : MunReady r k l root 0x20bace sp ret)
    (room : Room sp 64) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (row : HugeData slot (M r k)) :
    (hugeRange slot (R r k 6) (R r k 2) ∧ MunLarge r k (l+37) root sp ret) ∨
    (¬hugeRange slot (R r k 6) (R r k 2) ∧ ∃ m, Returned r k m root ret sp invalid (localStack sp)) := by
  obtain ⟨a,cap,ps,ws,bx,v,len⟩ := munCapacity o h room di row
  have choice := munHugeCheck o a.atEnd cap
  rw [v,len] at choice
  rcases choice with ⟨ok,b,si,sz,ptr,procEq⟩|⟨bad,m,b⟩
  · exact .inl ⟨ok,⟨⟨b.atEnd,a.trail.after b.trail⟩,ptr.trans ps,
      ws.above (Above.plain b.trail.below),procEq.trans bx,si,sz⟩⟩
  · obtain ⟨c,pos,ax,_⟩ := munFinish o b.atEnd (b.ptr.trans ps)
      (ws.above (Above.plain b.trail.below)) low
    exact .inr ⟨bad,_,⟨⟨c.atEnd,a.trail.after (b.trail.trans c.trail)⟩,pos,ax.trans b.ax⟩⟩

theorem munLargeLate {v len : Word} (ok : hugeRange slot v len) (nz : len ≠ 0) :
    ¬unmapEarly v len ∧ ¬unmapValid v len := by
  have aligned := ok.2.1
  have lo := ok.1
  unfold hugePageSize at aligned
  unfold hugeVaBase at lo
  have baseAligned : v.toNat % 4096 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 4096 ∣ 0x200000) (Nat.dvd_of_mod_eq_zero aligned))
  refine ⟨fun bad => bad.elim (· baseAligned) nz,fun bad => ?_⟩
  have win := bad.2.2.1
  unfold inWindow at win
  omega

end VmClock
open VmClock

theorem sys_munmap_invalid (o : Ordinary r)
    (h : Here r k root 0x201340) (ptr : R r k 4 = sp) (room : Room sp 64)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (row : HugeData slot (M r k)) (bad : ¬unmapValid (R r k 6) (R r k 2))
    (badHuge : ¬(hugeRange slot (R r k 6) (R r k 2) ∧ R r k 2 ≠ 0)) :
    ∃ l, Returned r k l root ret sp invalid (localStack sp) := by
  by_cases early : unmapEarly (R r k 6) (R r k 2)
  · have a := unmapCheck o h (room.weaken (by decide)) ptr top low
    rwa [ite_eq_left early] at a
  rcases munEntry o h ptr (room.weaken (by decide)) top low early with ⟨ok,_⟩|⟨_,l,a⟩
  · exact False.elim (bad ok)
  rcases munFallback o a room low di row with ⟨ok,_⟩|⟨_,done⟩
  · exact False.elim (badHuge ⟨ok,fun z => early (.inr z)⟩)
  · exact done

end JobChannel.HTTPS.Agent.Low
