import Harness.Proofs.PickNextCall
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
theorem restoreRoot (o : Ordinary r) (hw : Hardware r) (sw : Bool)
    (h : Here r k (retryRoot cur sw) 0x20858a)
    (room : Room sp 80) (c : Parked r k sp j slot) (roots : Roots r k cur)
    (flag : (R r k 15).setWidth 8 = flagByte sw) :
    ∃ l, Walk r k l (rootOf cur) 0x2085c2 (area (down sp 80) 8) ∧
      Parked r l sp j slot ∧ R r l 0 = R r k 0 := by
  cases sw
  · have e0 := op20858a o h
    have e1 := op20858d o e0.atEnd true (by rw [e0.zero,flag]; rfl)
    refine ⟨k+2,⟨e1.atEnd,(e0.trail.trans e1.trail).widen (fun _ e => False.elim e)⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
    · rw [e1.regs 4,e0.regs 4,c.rsp]
    · rw [e1.regs 5,e0.regs 5,c.rbp]
    · rw [e1.regs 12,e0.regs 12,c.count]
    · rw [e1.regs 13,e0.regs 13,c.index]
    · rw [e1.regs 14,e0.regs 14,c.offset]
    · rw [e1.regs,e0.regs]
  have e0 := op20858a o h
  have e1 := op20858d o e0.atEnd false (by rw [e0.zero,flag]; rfl)
  have e2 := op20858f o e1.atEnd
  have e3 := op208595 o e2.atEnd
  have e4 := op20859c o e3.atEnd
  have e5 := op2085a1 o e4.atEnd
  have e6 := op2085a4 o e5.atEnd
  have e7 := op2085ab o e6.atEnd
  have e8 := op2085b0 o e7.atEnd
  have curVal : R r (k+3) 6 = (key cur).setWidth 64 := by
    rw [e2.val,(e0.trail.trans e1.trail).read _ _ (by decide) (fun _ _ => id),roots.current]
  have pm : R r (k+9) 2 = prevRootAddr cur := by
    rw [e8.val,e7.zero,e6.zero,e5.zero,e4.other 6 (by decide),e3.other 6 (by decide),
      curVal,e4.val,e7.val,e7.other 2 (by decide),e6.val,e5.regs 1,e4.other 1 (by decide),
      e3.val,curVal,selectRoot]
  have e9 := op2085b4 o e8.atEnd (a := prevRootAddr cur) (by rw [pm]; exact BitVec.add_zero _) (prevLoc cur)
  have oldRoot : R r (k+10) 7 = rootOf cur := by
    have bd := prevRange cur
    rw [e9.val,((((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail).trans e8.trail).read _ _ (by omega) (fun _ _ => id),roots.prev]
  have e10 := op2085b7 o e9.atEnd
  have e11 := callRoot o hw e10.atEnd ((e10.other 7 (by decide)).trans oldRoot) (rootOk cur)
    (sp := down sp 80) (by rw [e10.other 4 (by decide),e9.other 4 (by decide),e8.other 4 (by decide),e7.other 4 (by decide),e6.other 4 (by decide),e5.regs 4,e4.other 4 (by decide),e3.other 4 (by decide),e2.other 4 (by decide),e1.regs 4,e0.regs 4,c.rsp]; exact downSub sp 72 8)
    (room.push e10.atEnd.bank 80 (by decide)) 0xffffef2d bytes2085ba rfl (by decide)
  have e12 := op2085bf o e11.atEnd
  refine ⟨k+15,⟨e12.atEnd,((((((((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail).trans e8.trail).trans e9.trail).trans e10.trail).before e11.trail).after e12.trail)⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [e12.other 4 (by decide),e11.regs 4,e10.other 4 (by decide),e9.other 4 (by decide),e8.other 4 (by decide),e7.other 4 (by decide),e6.other 4 (by decide),e5.regs 4,e4.other 4 (by decide),e3.other 4 (by decide),e2.other 4 (by decide),e1.regs 4,e0.regs 4,c.rsp]
  · rw [e12.other 5 (by decide),e11.regs 5,e10.other 5 (by decide),e9.other 5 (by decide),e8.other 5 (by decide),e7.other 5 (by decide),e6.other 5 (by decide),e5.regs 5,e4.other 5 (by decide),e3.other 5 (by decide),e2.other 5 (by decide),e1.regs 5,e0.regs 5,c.rbp]
  · rw [e12.other 12 (by decide),e11.regs 12,e10.other 12 (by decide),e9.other 12 (by decide),e8.other 12 (by decide),e7.other 12 (by decide),e6.other 12 (by decide),e5.regs 12,e4.other 12 (by decide),e3.other 12 (by decide),e2.other 12 (by decide),e1.regs 12,e0.regs 12,c.count]
  · rw [e12.other 13 (by decide),e11.regs 13,e10.other 13 (by decide),e9.other 13 (by decide),e8.other 13 (by decide),e7.other 13 (by decide),e6.other 13 (by decide),e5.regs 13,e4.other 13 (by decide),e3.other 13 (by decide),e2.other 13 (by decide),e1.regs 13,e0.regs 13,c.index]
  · rw [e12.other 14 (by decide),e11.regs 14,e10.other 14 (by decide),e9.other 14 (by decide),e8.other 14 (by decide),e7.other 14 (by decide),e6.other 14 (by decide),e5.regs 14,e4.other 14 (by decide),e3.other 14 (by decide),e2.other 14 (by decide),e1.regs 14,e0.regs 14,c.offset]
  · rw [e12.val,e11.regs 15,e10.val,e9.other 0 (by decide),e8.other 0 (by decide),e7.other 0 (by decide),e6.other 0 (by decide),e5.regs 0,e4.other 0 (by decide),e3.other 0 (by decide),e2.other 0 (by decide),e1.regs 0,e0.regs 0]

theorem retryCall {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x208554)
    (room : Room sp 232) (c : Selected r k cur sp j slot) (roots : Roots r k cur)
    (blocked : D r k (field slot 688) 32 = 2) (cb : RetryAt r k cur slot rv Post) :
    ∃ l, Walk r k l (rootOf cur) 0x2085c2 (work sp slot rv) ∧ Parked r l sp j slot ∧
      R r l 0 = rv ∧ D r l (down sp 56) 64 = beginAt cur ∧
      D r l (down sp 64) 64 = field slot 688 ∧ D r l (field slot 688) 32 = 2 ∧
      AfterRetry r k l Post := by
  have room80 := room.weaken (by decide : 80 ≤ 232)
  have b48 := room.downNat 48 (by decide)
  have b56 := room.downNat 56 (by decide)
  have b64 := room.downNat 64 (by decide)
  have b80 := room.downNat 80 (by decide)
  have bot := room.lo
  have top := room.hi
  let sw := serviceSwitch r k cur slot
  obtain ⟨a,pa,al,localState⟩ := retryFlag o h room80 c roots
  have f1 : Trail r k (k+8) (scratch sp) := a.trail.widen (by
    unfold area scratch localStack; intros; omega)
  have r1 := roots.move f1 (by unfold scratch localStack; intros; omega)
  obtain ⟨l,b,pb,bl⟩ := rootBefore o hw sw a.atEnd room80 pa r1 (fun on => (serviceSwitch_iff.mp on).1)
  have f2 : Trail r k l (scratch sp) := f1.trans (b.trail.widen (by
    unfold area scratch localStack; intros; omega))
  have st : D r l (field slot 688) 32 = 2 := by
    rw [scratchRead f2 _ _ (by rw [fieldNat _ (by decide)]; omega),blocked]
  obtain ⟨m,d,pd,dl,ax,hpost⟩ := parkedCall o b.atEnd room pb st
    (Callback.move cb (f2.widen (stackBound (room.more 48 (by decide)).hi)))
  have t := b.trail.join d.trail
  have step : Trail r (k+8) m (work sp slot rv) := t.widen (by
    intro y hit
    rcases hit with hh | (hh | (hh | hh))
    · left; unfold scratch localStack; unfold area at hh; omega
    · left; unfold scratch localStack; unfold area at hh; omega
    · left; unfold scratch localStack; unfold localStack at hh; omega
    · exact .inr hh)
  have r2 := r1.move step (fun _ hit => workSafe hit)
  obtain ⟨u,e,pe,el⟩ := restoreRoot o hw sw d.atEnd room80 pd r2 (by rw [dl,bl,al])
  have tail := t.join e.trail
  have all := a.trail.join tail
  have frame : Trail r k u (work sp slot rv) := (f1.widen (fun _ hit => Or.inl hit)).trans (step.trans
    (e.trail.widen (by intro y hit; left; unfold scratch localStack; unfold area at hit; omega)))
  have below (y : Nat) (hy : transferByte slot y) : y < 0x1200000 ∨ 2^32 ≤ y := by
    have := transferHigh hy; omega
  refine ⟨u,⟨e.atEnd,frame⟩,pe,el.trans ax,?_,?_,?_,
    (hpost.before (f2.widen (stackBound (room.more 48 (by decide)).hi))).after
      (e.trail.widen (by intro y hit; left; unfold area at hit; omega))⟩
  · rw [all.read _ _ (by omega) (by
      unfold area syscallWrites localStack
      intro y hit bad
      by_cases tr : transferByte slot y
      · have := below y tr; omega
      simp only [tr,and_false,or_false] at bad; omega),c.localStart]
  · rw [tail.read _ _ (by omega) (by
      unfold area syscallWrites localStack
      intro y hit bad
      by_cases tr : transferByte slot y
      · have := below y tr; omega
      simp only [tr,and_false,or_false] at bad; omega),localState]
  · rw [workRead frame _ _ (fieldBound slot (by decide)),blocked]

end Sched
end JobChannel.HTTPS.Agent.Low
