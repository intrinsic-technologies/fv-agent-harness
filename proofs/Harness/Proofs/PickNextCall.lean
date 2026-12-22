import Harness.Proofs.PickNextBase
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
theorem retryFlag (o : Ordinary r) (h : Here r k (rootOf cur) 0x208554)
    (room : Room sp 80) (c : Selected r k cur sp j slot) (roots : Roots r k cur) :
    let sw := serviceSwitch r k cur slot
    Walk r k (k+8) (rootOf cur) (if sw then 0x208572 else 0x20857e) (area (down sp 64) 8) ∧
    Parked r (k+8) sp j slot ∧ (R r (k+8) 15).setWidth 8 = flagByte sw ∧
    D r (k+8) (down sp 64) 64 = field slot 688 := by
  let sw := serviceSwitch r k cur slot
  have e0 := op208554 o h (a := down sp 64) (by rw [c.rbp,local2]) (room.more 64 (by decide)).loc
  have e1 := op208558 o e0.atEnd
  have e2 := op20855b o e1.atEnd
  have e3 := op20855e o e2.atEnd
  have e4 := op208565 o e3.atEnd
  have e5 := op208569 o e4.atEnd
  have e6 := op20856c o e5.atEnd
  have low : 0x1200000 ≤ (down sp 64).toNat := by
    rw [room.downNat 64 (by decide)]; have := room.lo; omega
  have ix : Z r (k+2) = decide (idx slot = 0) := by
    rw [e1.zero,e0.regs 13,c.index]
  have curbit : Z r (k+4) = decide (key cur = 0) := by
    rw [e3.zero,(e0.trail.after (e1.trail.trans e2.trail)).read _ _ (by decide)
      (by have : (0x20d1f0 : Word).toNat = 0x20d1f0 := rfl; unfold area; omega),roots.current]
  have set : (R r (k+6) 15).setWidth 8 = flagByte sw := by
    rw [e5.val,lowByte,e4.val,lowByte,curbit,e4.other 0 (by decide),e3.regs 0,
      e2.val,lowByte,ix,flagAnd]
    rfl
  have e7 := op208570 o e6.atEnd sw (by rw [e6.zero,set,isOne])
  have rest := (((((e1.trail.trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail).trans e7.trail
  refine ⟨⟨e7.atEnd,e0.trail.after rest⟩,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [e7.regs 4,e6.regs 4,e5.other 4 (by decide),e4.other 4 (by decide),e3.regs 4,e2.other 4 (by decide),e1.regs 4,e0.regs 4,c.rsp]
  · rw [e7.regs 5,e6.regs 5,e5.other 5 (by decide),e4.other 5 (by decide),e3.regs 5,e2.other 5 (by decide),e1.regs 5,e0.regs 5,c.rbp]
  · rw [e7.regs 12,e6.regs 12,e5.other 12 (by decide),e4.other 12 (by decide),e3.regs 12,e2.other 12 (by decide),e1.regs 12,e0.regs 12,c.count]
  · rw [e7.regs 13,e6.regs 13,e5.other 13 (by decide),e4.other 13 (by decide),e3.regs 13,e2.other 13 (by decide),e1.regs 13,e0.regs 13,c.index]
  · rw [e7.regs 14,e6.regs 14,e5.other 14 (by decide),e4.other 14 (by decide),e3.regs 14,e2.other 14 (by decide),e1.regs 14,e0.regs 14,c.offset]
  · rw [e7.regs 15,e6.regs 15,set]
  · rw [rest.read _ _ (room.more 64 (by decide)).hi (fun _ _ => id),e0.val,c.state]

theorem rootBefore (o : Ordinary r) (hw : Hardware r) (sw : Bool)
    (h : Here r k (rootOf cur) (if sw then 0x208572 else 0x20857e))
    (room : Room sp 80) (c : Parked r k sp j slot) (roots : Roots r k cur)
    (svc : sw = true → slot = 0) :
    ∃ l, Walk r k l (retryRoot cur sw) 0x20857e (area (down sp 80) 8) ∧
      Parked r l sp j slot ∧ R r l 15 = R r k 15 := by
  cases sw
  · exact ⟨k,⟨h,.refl⟩,c,rfl⟩
  have eq := svc rfl
  subst slot
  have e0 := op208572 o h (a := field 0 728) rfl
    (fieldLoc _ (by decide))
  have e1 := callRoot o hw e0.atEnd (e0.val.trans roots.service) (rootOk (some 0))
    (sp := down sp 80) (by rw [e0.other 4 (by decide),c.rsp]; exact downSub sp 72 8)
    (room.push e0.atEnd.bank 80 (by decide)) 0xffffef6e bytes208579 rfl (by decide)
  refine ⟨k+4,⟨e1.atEnd,e0.trail.before e1.trail⟩,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [e1.regs 4,e0.other 4 (by decide),c.rsp]
  · rw [e1.regs 5,e0.other 5 (by decide),c.rbp]
  · rw [e1.regs 12,e0.other 12 (by decide),c.count]
  · rw [e1.regs 13,e0.other 13 (by decide),c.index]
  · rw [e1.regs 14,e0.other 14 (by decide),c.offset]
  · rw [e1.regs 15,e0.other 15 (by decide)]

theorem parkedCall {Post : Nat → Nat → Prop} (o : Ordinary r) (h : Here r k root 0x20857e)
    (room : Room sp 232) (c : Parked r k sp j slot) (blocked : D r k (field slot 688) 32 = 2)
    (cb : Callback r k root slot rv Post) :
    ∃ l, Walk r k l root 0x20858a (fun y => area (down sp 80) 8 y ∨
      syscallWrites (down sp 80) slot rv y) ∧ Parked r l sp j slot ∧
      R r l 15 = R r k 15 ∧ R r l 0 = rv ∧ AfterRetry r k l Post := by
  have e0 := op20857e o h
  have e1 : Push r (k+1) root 0x208280 (down sp 80) 0x20858a :=
    pushed e0.atEnd.bank (call o e0.atEnd.dest
      (by rw [show reg _ 4 = _ from e0.other 4 (by decide),c.rsp]; exact downSub sp 72 8)
      (room.push e0.atEnd.bank 80 (by decide)) 0xfffffcf6 bytes208585 (by decide))
  have di : R r (k+2) 7 = proc slot := by rw [e1.other 7 (by decide),e0.val,c.offset,procEq]
  have before := e0.trail.before e1.trail
  have st : D r (k+2) (field slot 688) 32 = 2 := by
    have lo := room.lo
    rw [before.read _ _ (by rw [fieldNat _ (by decide)]; omega) (by
      unfold area; rw [fieldNat _ (by decide),room.downNat 80 (by decide)]; omega),blocked]
  have path := before.widen (B := stackByte) (by
    have := room.lo; have := room.hi
    unfold area stackByte; rw [room.downNat 80 (by decide)]; omega)
  obtain ⟨l,ret,hpost⟩ := cb path e1.atEnd di e1.ptr (room.more 80 (by decide)) e1.top st
  have save (j : BitVec 5) (ok : callee j) (ne : j ≠ 4) (di : j ≠ 7) :
      R r l j = R r k j := by rw [ret.saved j ok ne,e1.other j ne,e0.other j di]
  refine ⟨l,⟨ret.atEnd,before.join ret.trail⟩,⟨?_,?_,?_,?_,?_⟩,?_,ret.result,
    ⟨k+2,l,before.order,ret.trail.order,Nat.le_refl _,path,hpost,.refl⟩⟩
  · rw [ret.ptr,show down sp 80 = down sp 72 - 8 from (downSub sp 72 8).symm,BitVec.sub_add_cancel]
  · rw [save 5 (by unfold callee; decide) (by decide) (by decide),c.rbp]
  · rw [save 12 (by unfold callee; decide) (by decide) (by decide),c.count]
  · rw [save 13 (by unfold callee; decide) (by decide) (by decide),c.index]
  · rw [save 14 (by unfold callee; decide) (by decide) (by decide),c.offset]
  · rw [save 15 (by unfold callee; decide) (by decide) (by decide)]

end Sched
end JobChannel.HTTPS.Agent.Low
