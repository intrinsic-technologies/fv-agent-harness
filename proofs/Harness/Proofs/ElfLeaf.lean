import Harness.Proofs.ElfChain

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

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}
variable {ph : Phase} {f : Body ph} {start : Nat} {vs : List Word} {z : Prop}

structure Leaf (f : Body ph) (start : Nat) (vs : List Word) (k : Nat) (p : Word) : Prop where
  dest : Reached f.r k f.root p
  trail : Trail f.r start k (ph.mask f.c)
  words : Words (M f.r k) (R f.r k 4) vs
  pos : R f.r k 4 = R f.r start 4
  regs : ∀ j, callee j → j ≠ 4 → j ≠ 5 → R f.r k j = R f.r start j

def LeafGuard (f : Body ph) (op : Op ph) :=
  ∀ {k : Nat}, f.first ≤ k → Reached f.r k f.root op.pc → ∀ c, op.guard c f.r k

def LeafFrom (f : Body ph) (start : Nat) (vs : List Word) (p : Word) (z : Prop) :=
  ∀ {k}, Leaf f start vs k p → z

theorem Leaf.step (h : Leaf f start vs k p) (o : Ordinary f.r) (op : Op ph) (pc : op.pc = p)
    (gd : ∀ c, op.guard c f.r k)
    (no : ∀ j, callee j → j ≠ 5 → j ∉ op.kill)
    (lo : 0x1200000 ≤ (R f.r start 4).toNat) :
    Leaf f start vs (k+1) (op.next f.r k) := by
  have d := Transfer.rebase h.dest pc.symm
  obtain ⟨e,tr,same⟩ := op.sound o d (gd f.c)
  have ptr := same 4 (no 4 (by decide) (by decide))
  refine ⟨e,h.trail.trans tr,?_,ptr.trans h.pos,fun j hc n4 n5 =>
    (same j (no _ hc n5)).trans (h.regs j hc n4 n5)⟩
  unfold Sched.R
  rw [ptr]
  apply h.words.above
  intro x ge lt
  have tr0 := (op.sound o d (gd ⟨0,0,f.c.who⟩)).2.1
  apply tr0.frame _ (.inl lt)
  have hx := Nat.le_trans (show 0x1200000 ≤ (R f.r k 4).toNat by rw [h.pos]; exact lo) ge
  have lay := layoutData f.c.who
  have sn := f.c.who.isLt
  have nz : (0 : Word).toNat = 0 := rfl
  cases ph <;> simp only [Phase.mask,validateChanges,commitChanges,loadChanges,Sched.localStack,
    pageChanges,leaves,userBytes,resetChanges,procBytes,area,nz] <;> omega

theorem Leaf.cases {b : Bool} (h : Leaf f start vs k (if b then p else q)) :
    Leaf f start vs k p ∨ Leaf f start vs k q := by
  cases b
  · exact .inr h
  · exact .inl h

theorem Leaf.beginFrame (h : Invocation f k p ret)
    (e : Pushed f.r k f.root q (R f.r k 4-8) (R f.r k 5)) :
    Leaf f (k+1) [R f.r k 5,ret] (k+1) q := by
  exact ⟨e.dest,.refl,e.words (vs := [ret]) ⟨h.top,True.intro⟩,rfl,fun _ _ _ _ => rfl⟩

theorem Leaf.finish (o : Ordinary f.r) (h : Invocation f k p ret)
    (e : Pushed f.r k f.root q (R f.r k 4-8) (R f.r k 5))
    (v : Leaf f (k+1) [R f.r k 5,ret] l a)
    (popPc : Slice a [0x5d]) (exitPc : Slice (a+1) [0xc3]) : BackTo f k ret := by
  have b : Popped f.r l f.root (a+1) (R f.r l 4) 5 (R f.r k 5) :=
    pop o v.dest rfl v.words.first 0x5d (by unfold PopOpcode; decide) (by decide) popPc
  have c := leave o b.dest b.ptr (v.words.shift b.below).first h.low exitPc
  have t := trailOfFlow (Transfer.pushAt e h.le).1 fun _ hit => ph.stack f.c hit
  refine ⟨l+2,c.dest,?_,?_,(t.trans v.trail).trans (trailStill (b.still.trans c.still))⟩
  · refine c.val.trans ?_
    have eq := v.pos
    unfold Sched.R at eq ⊢
    rw [eq,e.ptr,BitVec.sub_add_cancel]
  · intro j hc nj
    refine (c.other j nj).trans ?_
    by_cases eq : j = 5
    · subst j; exact b.val
    exact (b.regs j eq nj).trans ((v.regs j hc nj eq).trans (e.regs j nj))

end JobChannel.HTTPS.Agent.Low.ElfExec
