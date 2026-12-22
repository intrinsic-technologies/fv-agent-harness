import Harness.Proofs.HybridOps
import Harness.Proofs.ElfLeaf

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

open HybridBytes

variable {f : Body .load} {k j start : Nat} {vs : List Word} {ret p q : Word}

structure LookupAccess (f : Body .load) : Prop where
  at207b96 : ∀ {k}, f.first ≤ k → Reached f.r k f.root 0x207b96 →
    Backed (M f.r k) ((R f.r k 0 <<< 3) + 0x20d020) 8
  at207b9e : ∀ {k}, f.first ≤ k → Reached f.r k f.root 0x207b9e →
    Backed (M f.r k) ((R f.r k 0 <<< 3) + 0x20d0a0) 8
  at207bb3 : ∀ {k}, f.first ≤ k → Reached f.r k f.root 0x207bb3 →
    Backed (M f.r k) ((R f.r k 0 <<< 3) + 0x20d120) 8
  at207bee : ∀ {k}, f.first ≤ k → Reached f.r k f.root 0x207bee →
    Backed (M f.r k) (R f.r k 9 + (R f.r k 0 <<< 3) + 0x0) 8
  at207c83 : ∀ {k}, f.first ≤ k → Reached f.r k f.root 0x207c83 →
    Backed (M f.r k) ((R f.r k 0 <<< 3) + 0x20d120) 8
  at207caf : ∀ {k}, f.first ≤ k → Reached f.r k f.root 0x207caf →
    Backed (M f.r k) (R f.r k 0 + (R f.r k 7 <<< 3) + 0x0) 8

private theorem Leaf.writeReg {d : BitVec 5} {v : Word}
    (h : Leaf f start vs k p) (e : Changed f.r k f.root q d v)
    (ok : ∀ x, callee x → x ≠ 5 → x ≠ d) : Leaf f start vs (k+1) q := by
  have ptr := e.other 4 (ok 4 (by decide) (by decide))
  exact ⟨e.dest,h.trail.trans (trailStill e.still),
    h.words.survive ⟨.plain e.below,ptr⟩,ptr.trans h.pos,
    fun x hx n4 n5 => (e.other x (ok x hx n5)).trans (h.regs x hx n4 n5)⟩

private theorem Leaf.keepRegs (h : Leaf f start vs k p) (e : Retained f.r k f.root q) :
    Leaf f start vs (k+1) q :=
  ⟨e.dest,h.trail.trans (trailStill e.still),h.words.survive ⟨.plain e.below,e.regs 4⟩,
    (e.regs 4).trans h.pos,fun x hx n4 n5 => (e.regs x).trans (h.regs x hx n4 n5)⟩

private theorem leafRun (o : Ordinary f.r) (g : LookupAccess f)
    (a : Invocation f k 0x207b90 ret) (room : Cell (M f.r k) (R f.r k 4-8)) :
    BackTo f k ret := by
  have e : Pushed f.r k f.root 0x207b91 (R f.r k 4-8) (R f.r k 5) :=
    push o a.dest rfl room 0x55 (by unfold PushOpcode; decide) b207b90
  have st := Nat.le_succ_of_le a.path.order
  have finish : LeafFrom f (k+1) [R f.r k 5,ret] 0x207cfd (BackTo f k ret) :=
    fun {_} h => Leaf.finish o a e h b207cfd b207cfe
  have fail : LeafFrom f (k+1) [R f.r k 5,ret] 0x207ced (BackTo f k ret) := by
    intro j h
    have h := h.writeReg (Transfer.op207ced o h.dest) (by decide +kernel)
    exact Leaf.finish o a e h b207cef b207cf0
  have huge : LeafFrom f (k+1) [R f.r k 5,ret] 0x207c83 (BackTo f k ret) := by
    intro j h
    have h := h.writeReg (Transfer.op207c83 o h.dest (g.at207c83 (Nat.le_trans st h.trail.order) h.dest)) (by decide +kernel)
    have h := h.writeReg (Transfer.op207c8b o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207c92 o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207c95 o h.dest).1 (by decide +kernel)
    have h := h.writeReg (Transfer.op207c99 o h.dest).1 (by decide +kernel)
    have h := h.writeReg (Transfer.op207ca3 o h.dest).1 (by decide +kernel)
    have h := h.writeReg (Transfer.op207cab o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207caf o h.dest (g.at207caf (Nat.le_trans st h.trail.order) h.dest)) (by decide +kernel)
    have h := h.writeReg (Transfer.op207cb3 o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207cb5 o h.dest) (by decide +kernel)
    have h := h.keepRegs (Transfer.op207cb7 o h.dest).1
    rcases (h.keepRegs (cond8 o h.dest 5 0x32 _ rfl b207cb9 (by decide))).cases with hit | h
    · exact fail hit
    have h := h.writeReg (Transfer.op207cbb o h.dest) (by decide +kernel)
    have h := h.keepRegs (Transfer.op207cbd o h.dest).1
    rcases (h.keepRegs (cond8 o h.dest 5 0x38 _ rfl b207cc3 (by decide))).cases with hit | h
    · exact finish hit
    have h := h.writeReg (Transfer.op207cc5 o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207ccf o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207cd2 o h.dest) (by decide +kernel)
    have h := h.keepRegs (Transfer.op207cd9 o h.dest).1
    rcases (h.keepRegs (cond8 o h.dest 2 0x1f _ rfl b207cdc (by decide))).cases with hit | h
    · exact finish hit
    have h := h.writeReg (Transfer.op207cde o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207ce5 o h.dest) (by decide +kernel)
    have h := h.keepRegs (Transfer.op207ce8 o h.dest).1
    rcases (h.keepRegs (cond8 o h.dest 6 0x4 _ rfl b207ceb (by decide))).cases with hit | h
    · have h := hit
      have h := h.writeReg (Transfer.op207cf1 o h.dest) (by decide +kernel)
      have h := h.writeReg (Transfer.op207cf7 o h.dest) (by decide +kernel)
      have h := h.writeReg (Transfer.op207cfa o h.dest) (by decide +kernel)
      exact finish h
    · exact fail h
  have high : LeafFrom f (k+1) [R f.r k 5,ret] 0x207c2e (BackTo f k ret) := by
    intro j h
    have h := h.writeReg (Transfer.op207c2e o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207c31 o h.dest).1 (by decide +kernel)
    rcases (h.keepRegs (cond32 o h.dest 4 0xb2 _ rfl b207c35 (by decide))).cases with hit | h
    · exact fail hit
    have h := h.writeReg (Transfer.op207c3b o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207c45 o h.dest) (by decide +kernel)
    have h := h.writeReg (Transfer.op207c48 o h.dest) (by decide +kernel)
    have h := h.keepRegs (Transfer.op207c4c o h.dest).1
    rcases (h.keepRegs (cond8 o h.dest 3 0xd _ rfl b207c53 (by decide))).cases with hit | h
    · have h := hit
      have h := h.writeReg (Transfer.op207c62 o h.dest) (by decide +kernel)
      have h := h.writeReg (Transfer.op207c69 o h.dest) (by decide +kernel)
      have h := h.keepRegs (Transfer.op207c6d o h.dest).1
      have h := h.writeReg (Transfer.op207c74 o h.dest).1 (by decide +kernel)
      have h := h.writeReg (Transfer.op207c7a o h.dest) (by decide +kernel)
      have h := h.keepRegs (Transfer.op207c7e o h.dest).1
      rcases (h.keepRegs (cond8 o h.dest 3 0x6a _ rfl b207c81 (by decide))).cases with hit | h
      · exact fail hit
      exact huge h
    have h := h.writeReg (Transfer.op207c55 o h.dest) (by decide +kernel)
    have h := h.keepRegs (Transfer.op207c58 o h.dest).1
    rcases (h.keepRegs (cond8 o h.dest 2 0x26 _ rfl b207c5b (by decide))).cases with hit | h
    · exact huge hit
    exact fail (h.keepRegs (jump32 o h.dest 0x8b b207c5d (by decide)))
  have h := Leaf.beginFrame a e
  have h := h.writeReg (Transfer.op207b91 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207b94 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207b96 o h.dest (g.at207b96 (Nat.le_trans st h.trail.order) h.dest)) (by decide +kernel)
  have h := h.writeReg (Transfer.op207b9e o h.dest (g.at207b9e (Nat.le_trans st h.trail.order) h.dest)) (by decide +kernel)
  have h := h.writeReg (Transfer.op207ba6 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207ba9 o h.dest) (by decide +kernel)
  have h := h.keepRegs (Transfer.op207bad o h.dest).1
  rcases (h.keepRegs (cond8 o h.dest 5 0x7b _ rfl b207bb1 (by decide))).cases with hit | h
  · exact high hit
  have h := h.writeReg (Transfer.op207bb3 o h.dest (g.at207bb3 (Nat.le_trans st h.trail.order) h.dest)) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bbb o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bc2 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bc5 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bc9 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bd3 o h.dest) (by decide +kernel)
  have h := h.keepRegs (Transfer.op207bd6 o h.dest).1
  have h := h.writeReg (Transfer.op207bd9 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bdd o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207be7 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bea o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bee o h.dest (g.at207bee (Nat.le_trans st h.trail.order) h.dest)) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bf2 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207bf4 o h.dest) (by decide +kernel)
  have h := h.keepRegs (Transfer.op207bf6 o h.dest).1
  rcases (h.keepRegs (cond32 o h.dest 5 0xed _ rfl b207bfa (by decide))).cases with hit | h
  · exact fail hit
  have h := h.writeReg (Transfer.op207c00 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207c0a o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207c0d o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207c10 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207c16 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207c19 o h.dest) (by decide +kernel)
  have h := h.keepRegs (Transfer.op207c1b o h.dest).1
  have h := h.writeReg (Transfer.op207c1e o h.dest) (by decide +kernel)
  have h := h.keepRegs (Transfer.op207c22 o h.dest).1
  have h := h.writeReg (Transfer.op207c25 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op207c29 o h.dest) (by decide +kernel)
  exact Leaf.finish o a e h b207c2c b207c2d

theorem translateRun (o : Ordinary f.r) (g : LookupAccess f)
    (a : Invocation f k 0x2056b0 ret) (room : Cell (M f.r k) (R f.r k 4-8)) :
    BackTo f k ret := by
  have e : Pushed f.r k f.root 0x2056b1 (R f.r k 4-8) (R f.r k 5) :=
    push o a.dest rfl room 0x55 (by unfold PushOpcode; decide) b2056b0
  have h := Leaf.beginFrame a e
  have h := h.writeReg (Transfer.op2056b1 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op2056b4 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op2056b9 o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op2056bc o h.dest) (by decide +kernel)
  have h := h.writeReg (Transfer.op2056c0 o h.dest) (by decide +kernel)

  have b : Popped f.r (k+6) f.root 0x2056c7 (R f.r (k+6) 4) 5 (R f.r k 5) :=
    pop o h.dest rfl h.words.first 0x5d (by unfold PopOpcode; decide) (by decide) b2056c6
  have c : Retained f.r (k+7) f.root 0x207b90 :=
    jump32 o b.dest 0x24c4 b2056c7 (by decide)
  have ptr : R f.r (k+8) 4 = R f.r (k+6) 4 + 8 := (c.regs 4).trans b.ptr
  have pos : R f.r (k+8) 4 = R f.r k 4 := by
    rw [ptr,h.pos]
    unfold Sched.R
    rw [e.ptr,BitVec.sub_add_cancel]
  have t := trailOfFlow (Transfer.pushAt e a.le).1 fun _ hit => Phase.stack .load f.c hit
  have trail := (t.trans h.trail).trans (trailStill (b.still.trans c.still))
  have call : Invocation f (k+8) 0x207b90 ret :=
    ⟨c.dest,by rw [ptr]; exact h.words.rest.first.move (b.still.trans c.still).frame,
      a.low,by rw [pos]; exact a.le,a.path.trans trail⟩
  have next : Cell (M f.r (k+8)) (R f.r (k+8) 4-8) := by
    rw [ptr,BitVec.add_sub_cancel]
    exact (h.words.first.move (b.still.trans c.still).frame).toCell
  obtain ⟨l,v⟩ := leafRun o g call next
  refine ⟨l,v.dest,by rw [v.ptr,pos],?_,trail.trans v.trail⟩
  intro d hd nd
  refine (v.keep d hd nd).trans ((c.regs d).trans ?_)
  by_cases eq : d = 5
  · subst d; exact b.val
  exact (b.regs d eq nd).trans ((h.regs d hd nd eq).trans (e.regs d nd))

end JobChannel.HTTPS.Agent.Low.ElfExec
