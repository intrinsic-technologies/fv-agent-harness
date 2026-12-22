import Harness.Proofs.SwitchToRoot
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

structure Dest (sp tf : Word) : Prop where
  lo : sp.toNat + 8 ≤ tf.toNat
  hi : tf.toNat + 176 ≤ 0x1600000

theorem Dest.pos (t : Dest sp tf) (hj : j < 22) :
    (plus tf (8*j)).toNat = tf.toNat + 8*j :=
  small_add (by have := t.hi; omega)

def copyPC (j : Nat) : Word := if decide (j = 22) then 0x201fe1 else 0x201fd0

structure CopyRegs (r : KernelRun) (k : Nat) (sp tf saved : Word) (s : Slot) (j : Nat) : Prop
    extends SwitchRegs r k sp tf saved s where
  src : R r k 0 = row s 0
  count : R r k 1 = num j

theorem copyStart (o : Ordinary r) (h : Here r k root 0x201fc1)
    (c : SwitchRegs r k sp tf saved nxt) :
    Walk r k (k+3) root (copyPC 0) noWrite ∧ CopyRegs r (k+3) sp tf saved nxt 0 ∧
      segs (stage r (k+3)) = segs (stage r k) := by
  have e0 := op201fc1 o h
  have e1 := op201fc9 o e0.atEnd
  have e2 := op201fcb o e1.atEnd
  refine ⟨⟨e2.atEnd,(e0.trail.trans e1.trail).trans e2.trail⟩,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · rw [e2.regs 3,e1.other 3 (by decide),e0.other 3 (by decide),c.buf]
  · rw [e2.regs 4,e1.other 4 (by decide),e0.other 4 (by decide),c.rsp]
  · rw [e2.regs 12,e1.other 12 (by decide),e0.other 12 (by decide),c.base]
  · rw [e2.regs 13,e1.other 13 (by decide),e0.other 13 (by decide),c.saved]
  · rw [e2.regs 14,e1.other 14 (by decide),e0.other 14 (by decide),c.index]
  · rw [e2.regs 0,e1.other 0 (by decide),e0.val,c.base]; exact offset _ 512
  · rw [e2.regs 1,e1.val]; rfl
  · exact congrArg (segs (α := Unit)) (e2.fixed.trans (e1.fixed.trans e0.fixed))

theorem copyBits (hj : j < 22) :
    num j <<< 3 = BitVec.ofNat 64 (8*j) ∧ num j + 1 = num (j+1) ∧
    decide (num (j+1) = 22) = decide (j+1 = 22) := by
  exact (by decide +kernel : ∀ b : Fin 22, num b.val <<< 3 = BitVec.ofNat 64 (8*b.val) ∧
    num b.val + 1 = num (b.val+1) ∧ decide (num (b.val+1) = 22) = decide (b.val+1 = 22)) ⟨j,hj⟩

theorem copyOne (o : Ordinary r) (room : Room sp 128) (t : Dest sp tf) (hj : j < 22)
    (h : Here r k root (copyPC j)) (c : CopyRegs r k sp tf saved nxt j) :
    Walk r k (k+5) root (copyPC (j+1)) (area (plus tf (8*j)) 8) ∧
    CopyRegs r (k+5) sp tf saved nxt (j+1) ∧ segs (stage r (k+5)) = segs (stage r k) ∧
    D r (k+5) (plus tf (8*j)) 64 = D r k (row nxt j) 64 := by
  have addr : row nxt 0 + (num j <<< 3) + 0 = row nxt j :=
    (by decide +kernel : ∀ (s : Slot) (b : Fin 22),
      row s 0 + (num b.val <<< 3) + 0 = row s b.val) nxt ⟨j,hj⟩
  obtain ⟨shift,inc,flag⟩ := copyBits hj
  have low := room.floor
  have start := t.lo
  have endAt := t.hi
  have dest := t.pos hj
  rw [show copyPC j = 0x201fd0 by simp [copyPC,show j ≠ 22 by omega]] at h
  have e0 := op201fd0 o h (a := row nxt j) (by rw [c.src,c.count,addr])
    (fieldLoc nxt (off := 512+8*j) (by omega))
  have e1 := op201fd4 o e0.atEnd (a := plus tf (8*j))
    (by rw [e0.other 3 (by decide),e0.other 1 (by decide),c.buf,c.count,shift]; exact BitVec.add_zero _)
    (.inr ⟨by omega,by omega⟩)
  have e2 := op201fd8 o e1.atEnd
  have count : R r (k+3) 1 = num (j+1) := by
    rw [e2.val,e1.regs 1,e0.other 1 (by decide),c.count,inc]
  have e3 := op201fdb o e2.atEnd
  have e4 := op201fdf o e3.atEnd (decide (j+1=22)) (by rw [e3.zero,count,flag])
  have rest := (e2.trail.trans e3.trail).trans e4.trail
  refine ⟨⟨e4.atEnd,(e0.trail.before e1.trail).after rest⟩,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩
  · rw [e4.regs 3,e3.regs 3,e2.other 3 (by decide),e1.regs 3,e0.other 3 (by decide),c.buf]
  · rw [e4.regs 4,e3.regs 4,e2.other 4 (by decide),e1.regs 4,e0.other 4 (by decide),c.rsp]
  · rw [e4.regs 12,e3.regs 12,e2.other 12 (by decide),e1.regs 12,e0.other 12 (by decide),c.base]
  · rw [e4.regs 13,e3.regs 13,e2.other 13 (by decide),e1.regs 13,e0.other 13 (by decide),c.saved]
  · rw [e4.regs 14,e3.regs 14,e2.other 14 (by decide),e1.regs 14,e0.other 14 (by decide),c.index]
  · rw [e4.regs 0,e3.regs 0,e2.other 0 (by decide),e1.regs 0,e0.other 0 (by decide),c.src]
  · rw [e4.regs 1,e3.regs 1,count]
  · exact congrArg (segs (α := Unit))
      (e4.fixed.trans (e3.fixed.trans (e2.fixed.trans (e1.fixed.trans e0.fixed))))
  · rw [rest.read _ _ (by omega) (fun _ _ => id),e1.val,e0.val]

theorem copyLoop (o : Ordinary r) (room : Room sp 128) (t : Dest sp tf)
    (h : Here r k root 0x201fc1) (c : SwitchRegs r k sp tf saved nxt) (n : Nat) (hn : n ≤ 22) :
    ∃ l, Walk r k l root (copyPC n) (area tf 176) ∧ CopyRegs r l sp tf saved nxt n ∧
      segs (stage r l) = segs (stage r k) ∧
      ∀ j < n, D r l (plus tf (8*j)) 64 = D r k (row nxt j) 64 := by
  induction n with
  | zero =>
    obtain ⟨a,b,seg⟩ := copyStart o h c
    exact ⟨_,⟨a.atEnd,a.trail.widen (fun _ hit => False.elim hit)⟩,b,seg,by intros; omega⟩
  | succ n ih =>
    obtain ⟨l,a,b,seg,done⟩ := ih (by omega)
    obtain ⟨e,g,sg,word⟩ := copyOne o room t hn a.atEnd b
    have pos := t.pos hn
    have bd := t.hi
    have lo := t.lo
    have low := room.lo
    refine ⟨l+5,⟨e.atEnd,a.trail.trans (e.trail.widen ?_)⟩,g,sg.trans seg,?_⟩
    · unfold area; omega
    intro j hj
    by_cases eq : j = n
    · subst j
      rw [word,a.trail.read _ _ (by rw [rowNat _ hn]; omega) (by unfold area; rw [rowNat _ hn]; omega)]
    have posj := t.pos (j := j) (by omega)
    exact (e.trail.read _ _ (by omega) (by unfold area; omega)).trans (done _ (by omega))

end Sched
end JobChannel.HTTPS.Agent.Low
