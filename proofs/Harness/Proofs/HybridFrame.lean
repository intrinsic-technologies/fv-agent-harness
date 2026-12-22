import Harness.Proofs.CopyPages
import Harness.Proofs.HybridOps
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}

open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart stackBelow)
variable {p q v x y : Word} {j : BitVec 5}

structure LeafSteps (r : KernelRun) (k l : Nat) : Prop where
  still : Still r k l
  kept : ∀ j, callee j → j ≠ 5 → reg (stage r l) j = reg (stage r k) j

theorem LeafSteps.trans (a : LeafSteps r k l) (b : LeafSteps r l n) : LeafSteps r k n :=
  ⟨a.still.trans b.still,fun j c ne => (b.kept j c ne).trans (a.kept j c ne)⟩

theorem changedLeaf (h : Changed r k root p j v) (free : ¬callee j ∨ j = 5) :
    LeafSteps r k (k+1) :=
  ⟨h.still,fun d c ne => h.other d (fun eq => by subst d; exact free.elim (· c) ne)⟩

theorem retainedLeaf (h : Retained r k root p) : LeafSteps r k (k+1) :=
  ⟨h.still,fun j _ _ => h.regs j⟩

theorem leafBack (o : Ordinary r)
    (top : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (store : Pushed r k root p (sp-8) (reg (stage r k) 5))
    (body : LeafSteps r (k+1) l)
    (dest : Reached r l root q) (ax : reg (stage r l) 0 = x)
    (part : Slice q [0x5d]) (next : Slice (q+1) [0xc3]) :
    Back r k (l+2) root ret sp ∧ reg (stage r (l+2)) 0 = x ∧
      Flow r k (l+2) (StackPart sp) := by
  have frame := Flow.push store (Nat.le_of_eq (stackBelow store.entry))
  have rbp : Contains (r.state l).cpu.external (sp-8) (reg (stage r k) 5) :=
    Contains.move ⟨store.keep store.entry,store.top⟩ body.still.frame
  have back := pop o dest ((body.kept 4 (by decide) (by decide)).trans store.ptr) rbp
    0x5d (by unfold PopOpcode; decide) (by decide) part
  have stack : reg (stage r (l+1)) 4 = sp := back.ptr.trans (BitVec.sub_add_cancel _ _)
  have past := body.still.trans back.still
  have first : Above (r.state (k+1)).cpu.external (r.state k).cpu.external sp :=
    fun x lo hi => frame.frame x (.inl hi) (fun hit => Nat.not_lt.mpr lo hit.2)
  have step := leave o back.dest stack (top.above (Nat.le_refl _) (first.trans (.plain past.frame))) low next
  have endAt := past.trans step.still
  refine ⟨⟨step.dest,step.val,?_,?_⟩,?_,frame.trans (.plain endAt)⟩
  · intro d ok ne
    rw [step.other d ne]
    by_cases base : d = 5
    · subst d
      exact back.val
    rw [back.regs d base ne,body.kept d ok base,store.regs d ne]
  · intro a lo hi
    rw [stepUp top.toCell] at lo
    exact (first.trans (.plain endAt.frame)) a (by omega) hi
  · rw [step.other 0 (by decide),back.regs 0 (by decide) (by decide),ax]

theorem ccBelow (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 2 = decide (x.toNat < y.toNat) := by
  rw [cc,f,condHolds_2,Refine.cmpSpec_CF]

theorem ccAtLeast (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 3 = decide (y.toNat ≤ x.toNat) := by
  rw [cc,f,condHolds_3,Refine.cmpSpec_CF,Bool.eq_iff_iff]
  simp

theorem ccSame (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 4 = decide (x = y) := by
  rw [cc,f,condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem ccNotZero (s : Cpu) : cc s 5 = !cc s 4 := by
  rw [cc,cc,condHolds_5,condHolds_4]

theorem slotNarrow (who : Fin 16) : (BitVec.ofNat 32 who.val).setWidth 64 = num who.val := by
  revert who
  decide

end Transfer
end JobChannel.HTTPS.Agent.Low
