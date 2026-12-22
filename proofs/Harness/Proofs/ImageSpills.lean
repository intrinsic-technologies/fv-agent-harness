import Harness.Proofs.ImageSetup
import Harness.Proofs.ImageHuge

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
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

structure CheckedImage (r : KernelRun) (k : Nat) (b : Word) (dst src : Fin 16) : Prop where
  ptr : reg (stage r k) 4 = b-80
  frame : reg (stage r k) 5 = b
  ax : reg (stage r k) 0 = num dst.val
  si : reg (stage r k) 6 = c6iMetalLayout.slotPml4 src + 0x23000
  source : reg (stage r k) 12 = c6iMetalLayout.slotPml4 src
  limit : reg (stage r k) 14 = num (Hybrid.hugePages src)

structure ImageSpills (m : Ram) (b : Word) (dst src : Fin 16) : Prop where
  target : Contains m (b-48) (c6iMetalLayout.slotPml4 dst)
  base : Contains m (b-56) (c6iMetalLayout.slotBase dst)
  source : Contains m (b-64) (c6iMetalLayout.slotPml4 src + 0x23000)

theorem ImageSpills.move (g : ImageSpills (M r k) b dst src)
    (bound : b.toNat ≤ 0x1600000) (lo : 96 ≤ b.toNat) (fl : Flow r k l (TableScratch (b-80) dst)) :
    ImageSpills (M r l) b dst src := by
  have pos := imageSpillNat lo
  have keep {a w : Word} (slot : Contains (M r k) a w) (ge : (b-80).toNat ≤ a.toNat) :
      Contains (M r l) a w := by
    apply flowContains fl slot
    intro j hj hit
    have := maskAway (by omega) hit
    have := slot.hi
    have := small_add (a := a) (i := j) (by omega)
    omega
  exact ⟨keep g.target (by omega),keep g.base (by omega),keep g.source (by omega)⟩

theorem imageStart (o : Ordinary r) (h : Reached r k root 0x20bc02)
    (g : CheckedImage r k b dst src) (lo : 96 ≤ b.toNat) (cells : Space (M r k) (b-40) 7)
    (live : LiveTables (M r k)) (ready : CopyReady r k root dst src) :
    Reached r (k+19) root 0x20bc73 ∧ ImageRegs r (k+19) (b-80) b dst src 0 ∧
    ImageSpills (M r (k+19)) b dst src ∧ Flow r k (k+19) (StackPart (b-40)) := by
  have pos := imageSpillNat lo
  have ct : Cell (M r k) (b-48) := by
    rw [show b-48 = b-40-8 by simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl]
    exact cells.fst
  have cb : Cell (M r k) (b-56) := by
    rw [show b-56 = b-40-8-8 by simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl]
    exact cells.rest.fst
  have cs : Cell (M r k) (b-64) := by
    rw [show b-64 = b-40-8-8-8 by simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl]
    exact cells.rest.rest.fst
  have low := cs.lo
  have high := ct.hi
  obtain ⟨d1,w1,_,_,r1,f1⟩ := Trap.store64Step o h 0x48 (by decide) (.base 5 (.d8 0xc0))
    (by decide) rfl rfl 6 b20bc02 (dst := b-64)
    (by change reg (stage r k) 5 + (0xc0#8).signExtend 64 = _
        rw [g.frame,BitVec.sub_eq_add_neg]; rfl) cs.writable cs.hi
  have v1 : memLoad (M r (k+1)) (b-64) 64 = reg (stage r k) 6 :=
    memLoad_after_store_self w1 cs.hi (by decide) (by decide)
  have ready1 := ready.move f1 (by intro x hx; omega)
  obtain ⟨s,d2,srcPt,tgt,cx,dx,k2⟩ := imageSourceTable o d1 ((r1 0).trans g.ax)
    ((r1 12).trans g.source) (live.flow f1) ready1.layout
  have first := f1.trans (.plain s)
  have ct' := first.cell ct
  obtain ⟨d3,w3,_,_,r3,f3⟩ := Trap.store64Step o d2 0x48 (by decide) (.base 5 (.d8 0xd0))
    (by decide) rfl rfl 6 b20bc35 (dst := b-48)
    (by change reg (stage r (k+11)) 5 + (0xd0#8).signExtend 64 = _
        rw [k2 5 (by decide) (by decide) (by decide) (by decide),r1,g.frame,BitVec.sub_eq_add_neg]; rfl)
    ct'.writable ct.hi
  have v3 : memLoad (M r (k+12)) (b-48) 64 = reg (stage r (k+11)) 6 :=
    memLoad_after_store_self w3 ct.hi (by decide) (by decide)
  have mid := first.join f3
  have ready3 := ready.move mid (by intro x hx; omega)
  have ax3 : reg (stage r (k+12)) 0 = num dst.val := by
    rw [r3,k2 0 (by decide) (by decide) (by decide) (by decide),r1,g.ax]
  obtain ⟨t,d4,child,start,idx,k4⟩ := imageTargetTable o d3 ax3 ((r3 1).trans cx)
    ((r3 2).trans dx) (live.flow mid) ready3.layout
  have cb' := (mid.trans (.plain t)).cell cb
  obtain ⟨d5,w5,_,_,r5,f5⟩ := Trap.store64Step o d4 0x48 (by decide) (.base 5 (.d8 0xc8))
    (by decide) rfl rfl 3 b20bc4f (dst := b-56)
    (by change reg (stage r (k+17)) 5 + (0xc8#8).signExtend 64 = _
        rw [k4 5 (by decide) (by decide) (by decide),r3,k2 5 (by decide) (by decide) (by decide)
          (by decide),r1,g.frame,BitVec.sub_eq_add_neg]; rfl) cb'.writable cb.hi
  have v5 : memLoad (M r (k+18)) (b-56) 64 = reg (stage r (k+17)) 3 :=
    memLoad_after_store_self w5 cb.hi (by decide) (by decide)
  have j := jump8 o d5 0x1e b20bc53 (by decide)
  have last : Flow r (k+12) (k+19) (RangeMask (b-56) 8) :=
    ((Flow.plain t).trans f5).trans (.plain j.still)
  have aft : Flow r (k+1) (k+19) (fun x => RangeMask (b-48) 8 x ∨ RangeMask (b-56) 8 x) :=
    ((Flow.plain s).trans f3).join last
  have full : Flow r k (k+19) (StackPart (b-40)) := (f1.join aft).allow (by
    intro x hx; unfold StackPart RangeMask at *; omega)
  refine ⟨j.dest,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨⟨full.cell ct,?_⟩,⟨full.cell cb,?_⟩,⟨full.cell cs,?_⟩⟩,full⟩
  · rw [j.regs,r5,idx]; rfl
  · rw [j.regs,r5,k4 4 (by decide) (by decide) (by decide),r3,
      k2 4 (by decide) (by decide) (by decide) (by decide),r1,g.ptr]
  · rw [j.regs,r5,k4 5 (by decide) (by decide) (by decide),r3,
      k2 5 (by decide) (by decide) (by decide) (by decide),r1,g.frame]
  · rw [j.regs,r5,k4 12 (by decide) (by decide) (by decide),r3,srcPt]
  · rw [j.regs,r5,child]
  · rw [j.regs,r5,k4 14 (by decide) (by decide) (by decide),r3,
      k2 14 (by decide) (by decide) (by decide) (by decide),r1,g.limit]
  · rw [j.regs,r5,start,slotPage]
    exact (BitVec.add_zero _).symm
  · exact (keepLoad last _ _ ct.hi (by intro x hx hit; unfold RangeMask at *; omega)).trans (v3.trans tgt)
  · exact (stillMemLoadEq j.still _ 64 cb.hi).trans (v5.trans start)
  · exact (keepLoad aft _ _ cs.hi (by intro x hx hit; unfold RangeMask at *; omega)).trans (v1.trans g.si)

end Channel
end JobChannel.HTTPS.Agent.Low
