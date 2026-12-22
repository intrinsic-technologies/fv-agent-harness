import Harness.Proofs.SwitchToReload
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
variable {tf saved : Word}

def reloadWrites (tf : Word) (nxt : Slot) (y : Nat) :=
  area tf 176 y ∨ area (field nxt 716) 4 y

structure Reloaded (r : KernelRun) (k l : Nat) (root sp tf saved : Word) (nxt : Slot) : Prop
    extends Walk r k l root 0x201ff5 (reloadWrites tf nxt) where
  ptr : R r l 4 = down sp 40
  stable : R r l 13 = saved
  segments : segs (stage r l) = segs (stage r k)
  mode : R r l 0 = (D r k (field nxt 716) 32).setWidth 64
  cleared : D r l (field nxt 716) 32 = 0
  image : ∀ j < 22, D r l (plus tf (8*j)) 64 = D r k (row nxt j) 64

theorem reloadRead (room : Room sp 128) (t : Dest sp tf)
    (tr : Trail r k l (reloadWrites tf nxt)) (a : Word) (n : Nat)
    (bd : a.toNat + n/8 ≤ 0x210b10)
    (miss : a.toNat + n/8 ≤ (field nxt 716).toNat ∨ (field nxt 716).toNat + 4 ≤ a.toNat) :
    D r l a n = D r k a n := by
  have := t.lo
  have := room.lo
  apply tr.read _ _ (by omega)
  unfold reloadWrites area
  omega

end Sched
open Sched

theorem reloadTrapframe {tf saved : Word} {nxt : Sched.Slot}
    (o : Ordinary r) (room : Room sp 128) (t : Dest sp tf)
    (h : Here r k root 0x201fc1) (c : SwitchRegs r k sp tf saved nxt) :
    ∃ l, Reloaded r k l root sp tf saved nxt := by
  obtain ⟨l,a,b,sg,done⟩ := copyLoop o room t h c 22 (by decide)
  have e0 := op201fe1 o a.atEnd (a := field nxt 716) (by rw [b.base]; exact offset _ 716)
    (fieldLoc nxt (by decide))
  have e1 := op201fe9 o e0.atEnd (a := field nxt 716)
    (by rw [e0.other 12 (by decide),b.base]; exact offset _ 716) (fieldLoc nxt (by decide))
  have last := e0.trail.before e1.trail
  have := t.lo
  have := t.hi
  have := room.lo
  refine ⟨l+2,⟨e1.atEnd,a.trail.join last⟩,?_,?_,?_,?_,e1.val,?_⟩
  · rw [e1.regs 4,e0.other 4 (by decide),b.rsp]
  · rw [e1.regs 13,e0.other 13 (by decide),b.saved]
  · exact (congrArg (segs (α := Unit)) (e1.fixed.trans e0.fixed)).trans sg
  · rw [e1.regs 0,e0.val,a.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega)
      (by unfold area; rw [fieldNat _ (by decide)]; omega)]
  · intro j hj
    have := t.pos hj
    exact (last.read _ _ (by omega) (by unfold area; rw [fieldNat _ (by decide)]; omega)).trans
      (done j hj)

end JobChannel.HTTPS.Agent.Low
