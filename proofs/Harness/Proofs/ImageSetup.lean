import Harness.Proofs.ImageSize
import Harness.Proofs.ImageStack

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

theorem imageSourceTable (o : Ordinary r) (h : Reached r k root 0x20bc06)
    (ax : reg (stage r k) 0 = num dst.val)
    (s : reg (stage r k) 12 = c6iMetalLayout.slotPml4 src)
    (live : LiveTables (M r k)) (lay : LayoutWords (M r k) dst src) :
    Still r k (k+10) ∧ Reached r (k+10) root 0x20bc35 ∧
    reg (stage r (k+10)) 12 = ptBlock src ∧
    reg (stage r (k+10)) 6 = c6iMetalLayout.slotPml4 dst ∧
    reg (stage r (k+10)) 1 = ptBlock dst ∧
    reg (stage r (k+10)) 2 = 0 ∧
    (∀ j, j ≠ 12 → j ≠ 6 → j ≠ 1 → j ≠ 2 → reg (stage r (k+10)) j = reg (stage r k) j) := by
  have h1 := op20bc06 o h
  have h2 := op20bc0e o h1.dest
  have h3 := op20bc11 o h2.dest
  have h4 := op20bc15 o h3.dest
  obtain ⟨h5,f5⟩ := op20bc18 o h4.dest
  have h6 := op20bc1b o h5.dest
  have z : cc (stage r (k+5)) 4 = true := by
    rw [f5,BitVec.and_self,h4.other 2 (by decide),h3.val,h2.val,h1.val,s]
    change decide (Transfer.ptBase src >>> 32 = 0) = true
    rw [Transfer.ptLow]; rfl
  have base : reg (stage r (k+6)) 12 = ptBlock src := by
    rw [h6.val,ite_eq_left z,h5.regs 1,h4.other 1 (by decide),h3.other 1 (by decide),
        h2.other 1 (by decide),h1.val,s]
    rfl
  have idx : reg (stage r (k+6)) 0 = num dst.val := by
    rw [h6.other 0 (by decide),h5.regs 0,h4.other 0 (by decide),h3.other 0 (by decide),h2.other 0 (by decide),
        h1.other 0 (by decide),ax]
  have st := (((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still)
  obtain ⟨bd,hi,_⟩ := layoutBounds dst
  have h7 := op20bc1f o h6.dest (by
      rw [idx]
      exact (live.flow (P := fun _ => False) (.plain st)).backed bd (by omega))
  have tgt : reg (stage r (k+7)) 6 = c6iMetalLayout.slotPml4 dst := by
    rw [h7.val,idx,stillMemLoadEq st _ 64 (by omega)]
    exact lay.target
  have h8 := op20bc27 o h7.dest
  have h9 := op20bc2e o h8.dest
  have h10 := op20bc31 o h9.dest
  have ptr : reg (stage r (k+10)) 1 = ptBlock dst := by
    rw [h10.other 1 (by decide),h9.other 1 (by decide),h8.val,tgt]
    rfl
  refine ⟨(((((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans h7.still).trans h8.still).trans h9.still).trans h10.still),h10.dest,?_,?_,?_,?_,?_⟩
  · rw [h10.other 12 (by decide),h9.other 12 (by decide),h8.other 12 (by decide),h7.other 12 (by decide),base]
  · rw [h10.other 6 (by decide),h9.other 6 (by decide),h8.other 6 (by decide),tgt]
  · exact ptr
  · rw [h10.val,h9.val,h8.val,tgt]
    exact Transfer.ptLow dst
  · intro j n12 n6 n1 n2
    rw [h10.other j n2,h9.other j n2,h8.other j n1,h7.other j n6,h6.other j n12,
      h5.regs j,h4.other j n12,h3.other j n2,h2.other j n2,h1.other j n1]

theorem imageTargetTable (o : Ordinary r) (h : Reached r k root 0x20bc39)
    (ax : reg (stage r k) 0 = num dst.val)
    (cx : reg (stage r k) 1 = ptBlock dst) (dx : reg (stage r k) 2 = 0)
    (live : LiveTables (M r k)) (lay : LayoutWords (M r k) dst src) :
    Still r k (k+5) ∧ Reached r (k+5) root 0x20bc4f ∧
    reg (stage r (k+5)) 13 = ptBlock dst ∧
    reg (stage r (k+5)) 3 = c6iMetalLayout.slotBase dst ∧
    reg (stage r (k+5)) 15 = 0 ∧
    (∀ j, j ≠ 13 → j ≠ 3 → j ≠ 15 → reg (stage r (k+5)) j = reg (stage r k) j) := by
  have h1 := op20bc39 o h
  obtain ⟨h2,f2⟩ := op20bc3d o h1.dest
  have h3 := op20bc40 o h2.dest
  have z : cc (stage r (k+2)) 4 = true := by
    rw [f2,h1.other 2 (by decide),dx]; rfl
  have base : reg (stage r (k+3)) 13 = ptBlock dst := by
    rw [h3.val,ite_eq_left z,h2.regs 1,h1.other 1 (by decide),cx]
  have idx : reg (stage r (k+3)) 0 = num dst.val := by
    rw [h3.other 0 (by decide),h2.regs 0,h1.other 0 (by decide),ax]
  have st := ((h1.still.trans h2.still).trans h3.still)
  obtain ⟨bd,hi⟩ := (layoutBounds dst).2.2
  have h4 := op20bc44 o h3.dest (by
      rw [idx]
      exact (live.flow (P := fun _ => False) (.plain st)).backed bd (by omega))
  have start : reg (stage r (k+4)) 3 = c6iMetalLayout.slotBase dst := by
    rw [h4.val,idx,stillMemLoadEq st _ 64 (by omega)]
    exact lay.base
  have h5 := op20bc4c o h4.dest
  refine ⟨((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still),h5.dest,?_,?_,?_,?_⟩
  · rw [h5.other 13 (by decide),h4.other 13 (by decide),base]
  · rw [h5.other 3 (by decide),start]
  · rw [h5.val]
  · intro j n13 n3 n15
    rw [h5.other j n15,h4.other j n3,h3.other j n13,h2.regs j,h1.other j n13]

end Channel
end JobChannel.HTTPS.Agent.Low
