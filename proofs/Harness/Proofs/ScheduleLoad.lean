import Harness.Proofs.ScheduleLoadFrame
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
variable {cur old : Option Slot} {j stop : Nat} {nxt : Slot} {rv : Word}
variable {tf : Word} {ans : Option Word}

structure Loaded (r : KernelRun) (k l : Nat) (sp tf ret : Word) (cur old : Option Slot)
    (nxt : Slot) (ans : Option Word) (Post : Nat → Nat → Prop := fun _ _ => True) : Prop
    extends Walk r k l (rootOf (some nxt)) ret (scheduleWrites sp tf cur old nxt ans),
      Tested r l nxt ans where
  ptr : R r l 4 = sp + 8
  saved : ∀ j, callee j → j ≠ 4 → R r l j = R r k j
  cr3 : (stage r l).CR3 = D r l (field nxt 728) 64
  current : D r l 0x20d1f0 32 = key (some nxt)
  owner : D r l 0x20d1f8 32 = key (some nxt)
  fp : touchFP r k l (rootOf cur) old nxt
  fs : cur ≠ some nxt → Installed (stage r l) (D r l (field nxt 736) 64)
  mode : R r l 0 = (D r k (field nxt 716) 32).setWidth 64
  cleared : D r l (field nxt 716) 32 = 0
  image : ∀ j < 22, D r l (plus tf (8*j)) 64 = D r l (row nxt j) 64
  entryImage : ∀ i < 22, D r l (plus tf (8*i)) 64 =
    if i = 14 then ans.getD (D r k (row nxt i) 64) else D r k (row nxt i) 64
  preserves : Preserved r k l nxt ans
  retry : ans.isSome → AfterRetry r k l Post

theorem afterPick (room : Room sp 128) (t : Dest sp tf)
    (sw : Trail r k l (switchWrites sp cur old nxt)) (cp : Trail r l u (reloadWrites tf nxt))
    (off n : Nat) (lo : 512 ≤ off) (hi : off+n/8 ≤ 912) (miss : off+n/8 ≤ 716 ∨ 720 ≤ off) :
    D r u (field nxt off) n = D r k (field nxt off) n := by
  refine (reloadRead room t cp _ _ (fieldBound _ hi) ?_).trans (switchField room sw _ _ _ lo hi)
  rw [fieldNat nxt (show off ≤ 912 by omega),fieldNat nxt (show 716 ≤ 912 by decide)]
  omega

theorem fpRange {i j : Nat} (h : touchFP r k l root old nxt) (lo : i ≤ k) (hi : l ≤ j) :
    touchFP r i j root old nxt := by
  intro ne
  obtain ⟨before,t,sl,sh,at_,arg⟩ := h ne
  refine ⟨?_,t,by omega,by omega,at_,arg⟩
  intro s eq
  obtain ⟨u,ul,uh,at_,arg⟩ := before s eq
  exact ⟨u,by omega,by omega,at_,arg⟩

theorem loadFinish {Post : Nat → Nat → Prop} (o : Ordinary r) (room : Room sp 128)
    (t : Dest sp tf) (low : ret.toNat < 2^32)
    (a : Chosen r k l sp tf ret cur nxt ans Post) (b : Switched r l u sp tf (R r k 13) cur old nxt)
    (cr : D r l (field nxt 728) 64 = rootOf (some nxt))
    (c : Reloaded r u j (rootOf (some nxt)) sp tf (R r k 13) nxt) :
    Loaded r k (j+6) sp tf ret cur old nxt ans Post := by
  have words := reloadWords room t c.trail k (a.words.above (switchAbove room b.trail))
  obtain ⟨e,seg,ptr,ax,regs⟩ := schedPop o c.atEnd c.ptr k words low c.stable
  have tail := c.trail.after e.trail
  have frame := (a.trail.join b.trail).join tail
  have read := afterPick room t b.trail tail
  have image (i : Nat) (hi : i < 22) :
      D r (j+6) (plus tf (8*i)) 64 = D r u (row nxt i) 64 := by
    have := t.hi
    have := t.pos hi
    exact (e.trail.read _ _ (by omega) (fun _ _ => id)).trans (c.image i hi)
  refine ⟨⟨e.atEnd,frame⟩,⟨?_,?_⟩,ptr,regs,?_,?_,?_,fpRange b.fp a.trail.order tail.order,
    ?_,?_,?_,?_,?_,preserve (frame.widen (fun _ => possibleSchedule room t)),
    fun hs => (a.retry hs).after ((b.trail.join tail).widen (fun _ => possiblePost room t))⟩
  · exact (read 688 32 (by decide) (by decide) (by decide)).trans a.runnable
  · intro v hv
    exact (read 624 64 (by decide) (by decide) (by decide)).trans (a.result v hv)
  · letI := binding r (j+6)
    exact e.atEnd.dest.ready.cr3eq.trans
      ((read 728 64 (by decide) (by decide) (by decide)).trans cr).symm
  · exact (reloadRead room t tail _ _ (by decide)
      (by left; rw [fieldNat _ (by decide)]; exact Nat.le_trans (by decide : (0x20d1f0 : Word).toNat + 32/8 ≤ 0x20d210) (by omega))).trans b.current
  · exact (reloadRead room t tail _ _ (by decide)
      (by left; rw [fieldNat _ (by decide)]; exact Nat.le_trans (by decide : (0x20d1f8 : Word).toNat + 32/8 ≤ 0x20d210) (by omega))).trans b.owner
  · intro ne
    rw [read 736 64 (by decide) (by decide) (by decide)]
    exact sameInstalled (seg.trans c.segments) (b.fs ne)
  · rw [ax,c.mode,switchField room b.trail _ 716 32 (by decide) (by decide),
      pickField a.trail 716 32 (by decide) (by decide)]
  · exact (e.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id)).trans c.cleared
  · intro i hi
    refine (image i hi).trans ?_
    exact (reloadRead room t tail _ _ (by rw [rowNat _ hi]; omega)
      (by left; rw [rowNat _ hi,fieldNat _ (by decide)]; omega)).symm
  · intro i hi
    exact (image i hi).trans ((switchField room b.trail nxt (512+8*i) 64 (by omega)
      (by omega)).trans (chosenWord a i hi))

end Sched
open Sched

theorem scheduleAndLoad {cur old : Option Sched.Slot} {nxt : Sched.Slot} {stop : Nat}
    {tf : Word} {ans : Option Word} {Post : Nat → Nat → Prop}
    (o : Ordinary r) (hw : Hardware r) (h : Here r k (rootOf cur) 0x201f30)
    (ptr : R r k 4 = sp) (room : Room sp 280) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (buf : R r k 7 = tf) (t : Dest sp tf)
    (roots : Roots r k cur) (owner : D r k 0x20d1f8 32 = key old)
    (cr : D r k (field nxt 728) 64 = rootOf (some nxt)) (plan : Plan r k cur stop nxt ans Post) :
    ∃ l, Loaded r k l sp tf ret cur old nxt ans Post := by
  have room128 := room.weaken (by decide : 128 ≤ 280)
  obtain ⟨l,a⟩ := schedulePick o hw h ptr room top buf roots plan
  have read (x : Word) (bd : x.toNat + 32/8 ≤ 0x20d210) : D r l x 32 = D r k x 32 :=
    pickRead a.trail _ _ (by omega) (by left; rw [fieldNat _ (by decide)]; omega)
  have root := (pickField a.trail 728 64 (by decide) (by decide)).trans cr
  obtain ⟨u,b⟩ := switchTo o hw a.atEnd room128 a.ax a.buf a.ptr a.stable
    ((read _ (by decide)).trans owner) ((read _ (by decide)).trans roots.current) root
  obtain ⟨j,c⟩ := reloadTrapframe o room128 t b.atEnd b.toSwitchRegs
  exact ⟨j+6,loadFinish o room128 t low a b root c⟩

end JobChannel.HTTPS.Agent.Low
