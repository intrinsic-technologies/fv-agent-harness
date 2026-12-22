import Harness.Proofs.ImageWorkerOps
import Harness.Proofs.HybridFrame
import Harness.Proofs.HybridLeafMath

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

theorem imageSizeBounds (slot : Fin 16) :
    0x20d000 ≤ ((num slot.val <<< 3)+0x20d0a0).toNat ∧
    ((num slot.val <<< 3)+0x20d0a0).toNat+8 ≤ 0x20d200 := by
  revert slot
  decide

theorem imageLimit (slot : Fin 16) :
    let w := (num (c6iMetalLayout.slotSize slot)+0xfffffffffc000000) >>> 21
    (0x4000001 : Word).toNat ≤ (num (c6iMetalLayout.slotSize slot)).toNat ∧
    (if decide (w.toNat < (0x4000 : Word).toNat) then w else 0x4000) =
      num (Hybrid.hugePages slot) := by
  revert slot
  decide +kernel

theorem imageDstSize (o : Ordinary r) (h : Reached r k root 0x20bb40)
    (idx : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 slot.val)
    (live : LiveTables (M r k)) (size : imageCapacity (M r k) slot = num (c6iMetalLayout.slotSize slot)) :
    Still r k (k+9) ∧ Reached r (k+9) root 0x20bb72 ∧
    reg (stage r (k+9)) 0 = num slot.val ∧
    reg (stage r (k+9)) 1 = num (Hybrid.hugePages slot) ∧
    (∀ j, j ≠ 0 → j ≠ 2 → j ≠ 1 → reg (stage r (k+9)) j = reg (stage r k) j) := by
  have h1 := op20bb40 o h
  have id1 : reg (stage r (k+1)) 0 = num slot.val := by
    rw [h1.val,lo,idx,Transfer.slotNarrow]
  obtain ⟨bd,hi⟩ := imageSizeBounds slot
  have h2 := op20bb42 o h1.dest (by rw [id1]; exact (live.flow (P := fun _ => False) (.plain h1.still)).backed bd (by omega))
  have sz : reg (stage r (k+2)) 2 = num (c6iMetalLayout.slotSize slot) := by
    rw [h2.val,id1,stillMemLoadEq h1.still _ 64 (by omega)]
    exact size
  obtain ⟨h3,f3⟩ := op20bb4a o h2.dest
  have h4 := cond8 o (p := 0x20bb51) h3.dest 3 0x4 true (by rw [Transfer.ccAtLeast f3,sz]; exact decide_eq_true (imageLimit slot).1) b20bb51 (by decide)
  have h5 := op20bb57 o h4.dest
  have h6 := op20bb5e o h5.dest
  obtain ⟨h7,f7⟩ := op20bb62 o h6.dest
  obtain ⟨h8,f8⟩ := op20bb69 o h7.dest
  have h9 := op20bb6e o h8.dest
  have flag : cc (stage r (k+8)) 2 = cc (stage r (k+7)) 2 := by rw [cc,f8]; rfl
  refine ⟨((((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans h7.still).trans h8.still).trans h9.still),h9.dest,?_,?_,?_⟩
  · rw [h9.other 0 (by decide),h8.other 0 (by decide),h7.regs 0,h6.other 0 (by decide),h5.other 0 (by decide),
      h4.regs 0,h3.regs 0,h2.other 0 (by decide),id1]
  · rw [h9.val,flag,Transfer.ccBelow f7,h8.val,h8.other 2 (by decide),
      h7.regs 2,h6.val,h5.val,h4.regs 2,h3.regs 2,
      sz]
    exact (imageLimit slot).2
  · intro j n0 n2 n1
    rw [h9.other j n1,h8.other j n1,h7.regs j,h6.other j n2,h5.other j n2,
      h4.regs j,h3.regs j,h2.other j n2,h1.other j n0]

theorem imageSrcSize (o : Ordinary r) (h : Reached r k root 0x20bb83)
    (idx : (reg (stage r k) 6).setWidth 32 = BitVec.ofNat 32 slot.val)
    (live : LiveTables (M r k)) (size : imageCapacity (M r k) slot = num (c6iMetalLayout.slotSize slot)) :
    Still r k (k+9) ∧ Reached r (k+9) root 0x20bbb7 ∧
    reg (stage r (k+9)) 2 = num slot.val ∧
    reg (stage r (k+9)) 14 = num (Hybrid.hugePages slot) ∧
    (∀ j, j ≠ 2 → j ≠ 6 → j ≠ 14 → reg (stage r (k+9)) j = reg (stage r k) j) := by
  have h1 := op20bb83 o h
  have id1 : reg (stage r (k+1)) 2 = num slot.val := by
    rw [h1.val,lo,idx,Transfer.slotNarrow]
  obtain ⟨bd,hi⟩ := imageSizeBounds slot
  have h2 := op20bb85 o h1.dest (by rw [id1]; exact (live.flow (P := fun _ => False) (.plain h1.still)).backed bd (by omega))
  have sz : reg (stage r (k+2)) 6 = num (c6iMetalLayout.slotSize slot) := by
    rw [h2.val,id1,stillMemLoadEq h1.still _ 64 (by omega)]
    exact size
  obtain ⟨h3,f3⟩ := op20bb8d o h2.dest
  have h4 := cond8 o (p := 0x20bb94) h3.dest 3 0x5 true (by rw [Transfer.ccAtLeast f3,sz]; exact decide_eq_true (imageLimit slot).1) b20bb94 (by decide)
  have h5 := op20bb9b o h4.dest
  have h6 := op20bba2 o h5.dest
  obtain ⟨h7,f7⟩ := op20bba6 o h6.dest
  obtain ⟨h8,f8⟩ := op20bbad o h7.dest
  have h9 := op20bbb3 o h8.dest
  have flag : cc (stage r (k+8)) 2 = cc (stage r (k+7)) 2 := by rw [cc,f8]; rfl
  refine ⟨((((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans h7.still).trans h8.still).trans h9.still),h9.dest,?_,?_,?_⟩
  · rw [h9.other 2 (by decide),h8.other 2 (by decide),h7.regs 2,h6.other 2 (by decide),h5.other 2 (by decide),
      h4.regs 2,h3.regs 2,h2.other 2 (by decide),id1]
  · rw [h9.val,flag,Transfer.ccBelow f7,h8.val,h8.other 6 (by decide),
      h7.regs 6,h6.val,h5.val,h4.regs 6,h3.regs 6,
      sz]
    exact (imageLimit slot).2
  · intro j n2 n6 n14
    rw [h9.other j n14,h8.other j n14,h7.regs j,h6.other j n6,h5.other j n6,
      h4.regs j,h3.regs j,h2.other j n6,h1.other j n2]

theorem imageScanStart (o : Ordinary r) (h : Reached r k root 0x20bbb7)
    (dx : reg (stage r k) 2 = num src.val)
    (live : LiveTables (M r k)) (lay : LayoutWords (M r k) dst src) :
    Still r k (k+7) ∧ Reached r (k+7) root 0x20bbe4 ∧
    reg (stage r (k+7)) 12 = c6iMetalLayout.slotPml4 src ∧
    reg (stage r (k+7)) 6 = c6iMetalLayout.slotPml4 src + 0x23000 ∧
    reg (stage r (k+7)) 7 = 0xffff800000003000 ∧
    (∀ j, j ≠ 7 → j ≠ 12 → j ≠ 2 → j ≠ 6 → reg (stage r (k+7)) j = reg (stage r k) j) := by
  have h1 := op20bbb7 o h
  obtain ⟨bd,hi,_⟩ := layoutBounds src
  have h2 := op20bbc1 o h1.dest (by
      rw [h1.other 2 (by decide),dx]
      exact (live.flow (P := fun _ => False) (.plain h1.still)).backed bd (by omega))
  have addr : reg (stage r (k+2)) 12 = c6iMetalLayout.slotPml4 src := by
    rw [h2.val,h1.other 2 (by decide),dx,stillMemLoadEq h1.still _ 64 (by omega)]
    exact lay.source
  have h3 := op20bbc9 o h2.dest
  have h4 := op20bbd1 o h3.dest
  obtain ⟨h5,f5⟩ := op20bbd4 o h4.dest
  obtain ⟨h6,f6⟩ := op20bbd8 o h5.dest
  have h7 := op20bbe0 o h6.dest
  have flag : cc (stage r (k+6)) 4 = true := by
    rw [show cc (stage r (k+6)) 4 = cc (stage r (k+5)) 4 by rw [cc,f6]; rfl,
      f5,h4.val,h3.val,addr,Transfer.hugePtLow]
    rfl
  refine ⟨((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans h7.still),h7.dest,?_,?_,?_,?_⟩
  · rw [h7.other 12 (by decide),h6.other 12 (by decide),h5.other 12 (by decide),h4.other 12 (by decide),h3.other 12 (by decide),
      addr]
  · rw [h7.val,ite_eq_left flag,h6.other 2 (by decide),h5.other 2 (by decide),h4.other 2 (by decide),
      h3.val,addr]
  · rw [h7.other 7 (by decide),h6.other 7 (by decide),h5.other 7 (by decide),h4.other 7 (by decide),h3.other 7 (by decide),
      h2.other 7 (by decide),h1.val]
  · intro j n7 n12 n2 n6
    rw [h7.other j n6,h6.other j n6,h5.other j n6,h4.other j n6,h3.other j n2,
      h2.other j n12,h1.other j n7]

end Channel
end JobChannel.HTTPS.Agent.Low
