import Harness.Proofs.PickNextRoot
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
def retryAnswer (v : Word) : Option Word := if v = block then none else some v

theorem retryCompare (o : Ordinary r) (h : Here r k root 0x2085c2)
    (room : Room sp 80) (c : Parked r k sp j slot)
    (ax : R r k 0 = rv) (first : D r k (down sp 56) 64 = beginAt cur)
    (saved : D r k (down sp 64) 64 = field slot 688)
    (blocked : D r k (field slot 688) 32 = 2) :
    Walk r k (k+7) root (if rv = block then 0x2085f0 else 0x2085e3) noWrite ∧
    Selected r (k+7) cur sp j slot ∧ R r (k+7) 0 = rv := by
  have e0 := op2085c2 o h (a := field slot 688) (by rw [c.offset]; exact offset _ 688)
    (fieldLoc _ (by decide))
  have e1 := op2085ca o e0.atEnd (a := down sp 56) (by rw [e0.regs 5,c.rbp,local1])
    (room.more 56 (by decide)).loc
  have e2 := op2085ce o e1.atEnd (a := down sp 64)
    (by rw [e1.other 5 (by decide),e0.regs 5,c.rbp,local2]) (room.more 64 (by decide)).loc
  have e3 := op2085d2 o e2.atEnd true (by rw [e2.zero,e1.zero,e0.zero,blocked]; rfl)
  have e4 := op2085d4 o e3.atEnd
  have e5 := op2085de o e4.atEnd
  have e6 := op2085e1 o e5.atEnd (decide (rv = block)) (by
    rw [e5.zero,e4.other 0 (by decide),e3.regs 0,e2.other 0 (by decide),e1.other 0 (by decide),e0.regs 0,ax,e4.val])
  have path := ((((((e0.trail.trans e1.trail).trans e2.trail).trans e3.trail).trans e4.trail).trans e5.trail).trans e6.trail)
  have next := e6.atEnd
  simp only [decide_eq_true_eq] at next
  refine ⟨⟨next,path⟩,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [e6.regs 4,e5.regs 4,e4.other 4 (by decide),e3.regs 4,e2.other 4 (by decide),e1.other 4 (by decide),e0.regs 4,c.rsp]
  · rw [e6.regs 5,e5.regs 5,e4.other 5 (by decide),e3.regs 5,e2.other 5 (by decide),e1.other 5 (by decide),e0.regs 5,c.rbp]
  · rw [e6.regs 6,e5.regs 6,e4.other 6 (by decide),e3.regs 6,e2.other 6 (by decide),e1.val,e0.trail.read _ _ (room.more 56 (by decide)).hi (fun _ _ => id),first]
  · rw [e6.regs 12,e5.regs 12,e4.other 12 (by decide),e3.regs 12,e2.other 12 (by decide),e1.other 12 (by decide),e0.regs 12,c.count]
  · rw [path.read _ _ (room.more 56 (by decide)).hi (fun _ _ => id),first]
  · rw [e6.regs 13,e5.regs 13,e4.other 13 (by decide),e3.regs 13,e2.other 13 (by decide),e1.other 13 (by decide),e0.regs 13,c.index]
  · rw [e6.regs 14,e5.regs 14,e4.other 14 (by decide),e3.regs 14,e2.other 14 (by decide),e1.other 14 (by decide),e0.regs 14,c.offset]
  · rw [e6.regs 2,e5.regs 2,e4.other 2 (by decide),e3.regs 2,e2.val,(e0.trail.trans e1.trail).read _ _ (room.more 64 (by decide)).hi (fun _ _ => id),saved]
  · rw [e6.regs 0,e5.regs 0,e4.other 0 (by decide),e3.regs 0,e2.other 0 (by decide),e1.other 0 (by decide),e0.regs 0,ax]

theorem commitResult (o : Ordinary r) (h : Here r k root 0x2085e3)
    (room : Room sp 80) (c : Selected r k cur sp j slot) (ax : R r k 0 = rv) :
    Walk r k (k+2) root 0x2085f0 (commitBytes slot) ∧ Selected r (k+2) cur sp j slot ∧
    D r (k+2) (field slot 688) 32 = 1 ∧ D r (k+2) (field slot 624) 64 = rv := by
  have e0 := op2085e3 o h (a := field slot 624) (by rw [c.offset]; exact offset _ 624)
    (fieldLoc _ (by decide))
  have e1 := op2085ea o e0.atEnd (a := field slot 688)
    (by rw [e0.regs 2,c.state]; exact BitVec.add_zero _) (fieldLoc _ (by decide))
  have tr := e0.trail.join e1.trail
  refine ⟨⟨e1.atEnd,tr⟩,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,e1.val,?_⟩
  · rw [e1.regs 4,e0.regs 4,c.rsp]
  · rw [e1.regs 5,e0.regs 5,c.rbp]
  · rw [e1.regs 6,e0.regs 6,c.start]
  · rw [e1.regs 12,e0.regs 12,c.count]
  · rw [tr.read _ _ (room.more 56 (by decide)).hi (by
      have := room.lo
      unfold area
      rw [room.downNat 56 (by decide),fieldNat _ (by decide),fieldNat _ (by decide)]
      omega),c.localStart]
  · rw [e1.regs 13,e0.regs 13,c.index]
  · rw [e1.regs 14,e0.regs 14,c.offset]
  · rw [e1.regs 2,e0.regs 2,c.state]
  · rw [e1.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (by
      unfold area; rw [fieldNat _ (by decide),fieldNat _ (by decide)]; omega),e0.val,ax]

structure Tested (r : KernelRun) (k : Nat) (s : Slot) (val : Option Word) : Prop where
  runnable : D r k (field s 688) 32 = 1
  result : ∀ v, val = some v → D r k (field s 624) 64 = v

theorem retryBlocked {Post : Nat → Nat → Prop} (o : Ordinary r) (hw : Hardware r)
    (h : Here r k (rootOf cur) 0x208554)
    (room : Room sp 232) (c : Selected r k cur sp j slot) (roots : Roots r k cur)
    (blocked : D r k (field slot 688) 32 = 2) (cb : RetryAt r k cur slot rv Post) :
    ∃ l, Walk r k l (rootOf cur) 0x2085f0 (scanned sp slot (retryAnswer rv)) ∧
      Selected r l cur sp j slot ∧
      (rv = block → D r l (field slot 688) 32 = 2) ∧
      (rv ≠ block → Tested r l slot (some rv)) ∧
      AfterRetry r k l Post := by
  have room80 := room.weaken (by decide : 80 ≤ 232)
  obtain ⟨l,a,pa,ax,first,saved,blk,hpost⟩ := retryCall o hw h room c roots blocked cb
  obtain ⟨b,pb,res⟩ := retryCompare o a.atEnd room80 pa ax first saved blk
  have full := a.trail.after b.trail
  have postB : AfterRetry r k (l+7) Post :=
    hpost.after (b.trail.widen (fun _ bad => False.elim bad))
  by_cases eq : rv = block
  · rw [ite_eq_left eq] at b
    refine ⟨l+7,⟨b.atEnd,full.widen ?_⟩,pb,fun _ => ?_,fun ne => False.elim (ne eq),postB⟩
    · intro y hit
      exact .inl (hit.elim id (fun h => False.elim (h.1 eq)))
    rw [b.trail.read _ _ (by rw [fieldNat _ (by decide)]; omega) (fun _ _ => id),blk]
  · rw [ite_eq_right eq] at b
    obtain ⟨d,pd,st,ret⟩ := commitResult o b.atEnd room80 pb res
    have postD : AfterRetry r k (l+9) Post :=
      postB.after (d.trail.widen (by
        intro y hc
        refine .inr (.inr ⟨slot, ?_⟩)
        unfold commitBytes area at hc
        rw [fieldNat _ (by decide), fieldNat _ (by decide)] at hc
        unfold area; rw [procNat]; omega))
    refine ⟨l+9,⟨d.atEnd,(full.join d.trail).widen ?_⟩,pd,fun hit => False.elim (eq hit),
      fun _ => ⟨st,fun v e => by cases e; exact ret⟩,postD⟩
    intro y hit
    rw [scanned,retryAnswer,ite_eq_right eq]
    rcases hit with (hs|⟨_,ht⟩)|hc
    · exact .inl hs
    · exact .inr ⟨rfl,.inr ht⟩
    · exact .inr ⟨rfl,.inl hc⟩

end Sched
end JobChannel.HTTPS.Agent.Low
