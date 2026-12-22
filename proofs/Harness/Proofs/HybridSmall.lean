import Harness.Proofs.HybridFrame
import Harness.Proofs.HybridLeafMath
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
open HybridBytes
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
variable {p q x y z a : Word} {write : Bool}

def entryWord (mem : Ram) (who : Fin 16) (va : Word) :=
  ramReadU64 mem (Hybrid.entryAddr who va.toNat)

theorem leafInit (o : Ordinary r) (h : Reached r k root 0x207b91)
    (di : lo (stage r k) 7 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = va) (words : BulkRow who (r.state k).cpu.external) :
    LeafSteps r k (k+7) ∧ Reached r (k+7) root 0x207bb1 ∧
    reg (stage r (k+7)) 0 = num who.val ∧
    reg (stage r (k+7)) 1 = c6iMetalLayout.slotBase who ∧
    reg (stage r (k+7)) 2 = num (c6iMetalLayout.slotSize who) ∧
    reg (stage r (k+7)) 6 = va ∧
    cc (stage r (k+7)) 4 = decide (Hybrid.baseWindow va.toNat) := by
  have h1 := op207b91 o h
  have h2 := op207b94 o h1.dest
  have idx : reg (stage r (k+2)) 0 = num who.val := by
    rw [h2.val,lo,h1.other 7 (by decide),show (reg (stage r k) 7).setWidth 32 = _ from di,slotNarrow]
  have row := words.move (Over.plain ((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).still).frame
  have h3 := op207b96 o h2.dest (by rw [idx]; exact row.baseRead)
  have row2 := words.move (Over.plain (((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).still).frame
  have h4 := op207b9e o h3.dest (by rw [h3.other 0 (by decide),idx]; exact row2.sizeRead)
  have h5 := op207ba6 o h4.dest
  have h6 := op207ba9 o h5.dest
  obtain ⟨h7,f7⟩ := op207bad o h6.dest
  refine ⟨(((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (retainedLeaf h7)),h7.dest,?_,?_,?_,?_,?_⟩
  · rw [h7.regs 0,h6.other 0 (by decide),h5.other 0 (by decide),h4.other 0 (by decide),h3.other 0 (by decide),
      idx]
  · rw [h7.regs 1,h6.other 1 (by decide),h5.other 1 (by decide),h4.other 1 (by decide),h3.val,
      idx,row.slotBase]
  · rw [h7.regs 2,h6.other 2 (by decide),h5.other 2 (by decide),h4.val,h3.other 0 (by decide),
      idx,row2.slotSize]
  · rw [h7.regs 6,h6.other 6 (by decide),h5.other 6 (by decide),h4.other 6 (by decide),h3.other 6 (by decide),
      h2.other 6 (by decide),h1.other 6 (by decide),si]
  · rw [ccSame f7,h6.val,h5.val,h4.other 6 (by decide),h3.other 6 (by decide),
      h2.other 6 (by decide),h1.other 6 (by decide),si,decide_eq_decide.mpr (leafTop va)]

theorem leafSmallRead (o : Ordinary r) (h : Reached r k root 0x207bb3)
    (idx : reg (stage r k) 0 = num who.val)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) (words : Row who (r.state k).cpu.external)
    (hb : Hybrid.baseWindow va.toNat)
    (page : Backed (r.state k).cpu.external (Hybrid.entryAddr who va.toNat) 8) :
    LeafSteps r k (k+15) ∧ Reached r (k+15) root 0x207bfa ∧
    reg (stage r (k+15)) 0 = entryWord (r.state k).cpu.external who va ∧
    reg (stage r (k+15)) 1 = c6iMetalLayout.slotBase who ∧
    reg (stage r (k+15)) 2 = num (c6iMetalLayout.slotSize who) ∧
    reg (stage r (k+15)) 6 = va ∧
    cc (stage r (k+15)) 4 = decide (Hybrid.permitted va.toNat (entryWord (r.state k).cpu.external who va)) := by
  have h1 := op207bb3 o h (by rw [idx]; exact words.pml4Read)
  have h2 := op207bbb o h1.dest
  have h3 := op207bc2 o h2.dest
  have h4 := op207bc5 o h3.dest
  have h5 := op207bc9 o h4.dest
  have h6 := op207bd3 o h5.dest
  obtain ⟨h7,f7⟩ := op207bd6 o h6.dest
  have pt : reg (stage r (k+7)) 7 = ptBase who := by
    rw [h7.regs 7,h6.other 7 (by decide),h5.other 7 (by decide),h4.other 7 (by decide),h3.other 7 (by decide),
        h2.val,h1.val,idx,words.slotPml4]
    rfl
  have sel : cc (stage r (k+7)) 4 = true := by
    rw [f7,BitVec.and_self,h6.other 8 (by decide),h5.other 8 (by decide),h4.val,
        h3.val,show reg (stage r (k+2)) 7 = ptBase who from (h3.other 7 (by decide)).symm.trans ((h4.other 7 (by decide)).symm.trans ((h5.other 7 (by decide)).symm.trans ((h6.other 7 (by decide)).symm.trans ((h7.regs 7).symm.trans pt)))),ptLow,decide_eq_true rfl]
  have h8 := op207bd9 o h7.dest
  have h9 := op207bdd o h8.dest
  have h10 := op207be7 o h9.dest
  have h11 := op207bea o h10.dest
  have addr : reg (stage r (k+11)) 9 + (reg (stage r (k+11)) 0 <<< 3) + 0 = Hybrid.entryAddr who va.toNat := by
    rw [h11.other 9 (by decide),h10.other 9 (by decide),h9.other 9 (by decide),h8.val,sel,
        ite_eq_left rfl,pt,h11.val,h10.val,h9.val,
        h9.other 6 (by decide),h8.other 6 (by decide),h7.regs 6,h6.other 6 (by decide),h5.other 6 (by decide),
        h4.other 6 (by decide),h3.other 6 (by decide),h2.other 6 (by decide),h1.other 6 (by decide),si]
    exact baseEntry hb
  have move := entryMove (who := who) (.inl hb) (((((((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (retainedLeaf h7)).trans (changedLeaf h8 (by decide))).trans (changedLeaf h9 (by decide))).trans (changedLeaf h10 (by decide))).trans (changedLeaf h11 (by decide))).still.high.ram
  have h12 := op207bee o h11.dest (by rw [addr]; exact move.2 page)
  have val : reg (stage r (k+12)) 0 = entryWord (r.state k).cpu.external who va := by
    rw [h12.val,addr,entryWord,←ramReadU64_eq_memLoad,move.1]
  have h13 := op207bf2 o h12.dest
  have h14 := op207bf4 o h13.dest
  obtain ⟨h15,f15⟩ := op207bf6 o h14.dest
  refine ⟨(((((((((((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (retainedLeaf h7)).trans (changedLeaf h8 (by decide))).trans (changedLeaf h9 (by decide))).trans (changedLeaf h10 (by decide))).trans (changedLeaf h11 (by decide))).trans (changedLeaf h12 (by decide))).trans (changedLeaf h13 (by decide))).trans (changedLeaf h14 (by decide))).trans (retainedLeaf h15)),h15.dest,?_,?_,?_,?_,?_⟩
  · rw [h15.regs 0,h14.other 0 (by decide),h13.other 0 (by decide),val]
  · rw [h15.regs 1,h14.other 1 (by decide),h13.other 1 (by decide),h12.other 1 (by decide),h11.other 1 (by decide),
      h10.other 1 (by decide),h9.other 1 (by decide),h8.other 1 (by decide),h7.regs 1,h6.other 1 (by decide),
      h5.other 1 (by decide),h4.other 1 (by decide),h3.other 1 (by decide),h2.other 1 (by decide),h1.other 1 (by decide),
      cx]
  · rw [h15.regs 2,h14.other 2 (by decide),h13.other 2 (by decide),h12.other 2 (by decide),h11.other 2 (by decide),
      h10.other 2 (by decide),h9.other 2 (by decide),h8.other 2 (by decide),h7.regs 2,h6.other 2 (by decide),
      h5.other 2 (by decide),h4.other 2 (by decide),h3.other 2 (by decide),h2.other 2 (by decide),h1.other 2 (by decide),
      dx]
  · rw [h15.regs 6,h14.other 6 (by decide),h13.other 6 (by decide),h12.other 6 (by decide),h11.other 6 (by decide),
      h10.other 6 (by decide),h9.other 6 (by decide),h8.other 6 (by decide),h7.regs 6,h6.other 6 (by decide),
      h5.other 6 (by decide),h4.other 6 (by decide),h3.other 6 (by decide),h2.other 6 (by decide),h1.other 6 (by decide),
      si]
  · rw [f15,h14.val,lo,h13.val,trim32,
      lo,val,decide_eq_decide.mpr (smallPerm hb _)]

theorem leafSmallFrame (o : Ordinary r) (h : Reached r k root 0x207c00)
    (ax : reg (stage r k) 0 = e)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) (hb : Hybrid.baseWindow va.toNat) :
    LeafSteps r k (k+11) ∧ Reached r (k+11) root 0x207c2c ∧
    reg (stage r (k+11)) 0 = if Hybrid.frameOK who va.toNat (cr3PhysAddr e) then
      cr3PhysAddr e + num (Hybrid.offset va.toNat) else 0 := by
  have h1 := op207c00 o h
  have h2 := op207c0a o h1.dest
  have pa : reg (stage r (k+2)) 0 = cr3PhysAddr e := by
    rw [h2.val,h1.other 0 (by decide),ax,h1.val]
    rfl
  have h3 := op207c0d o h2.dest
  have h4 := op207c10 o h3.dest
  have h5 := op207c16 o h4.dest
  have off : reg (stage r (k+5)) 6 = cr3PhysAddr e + num (Hybrid.offset va.toNat) := by
    rw [h5.val,h4.val,lo,h3.other 6 (by decide),h2.other 6 (by decide),
        h1.other 6 (by decide),si,h4.other 0 (by decide),h3.other 0 (by decide),pa,
        smallOffset hb]
  have h6 := op207c19 o h5.dest
  obtain ⟨h7,f7⟩ := op207c1b o h6.dest
  have h8 := op207c1e o h7.dest
  obtain ⟨h9,f9⟩ := op207c22 o h8.dest
  have h10 := op207c25 o h9.dest
  have h11 := op207c29 o h10.dest
  refine ⟨(((((((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (retainedLeaf h7)).trans (changedLeaf h8 (by decide))).trans (retainedLeaf h9)).trans (changedLeaf h10 (by decide))).trans (changedLeaf h11 (by decide))),h11.dest,?_⟩
  · rw [h11.val,h10.val,ccBelow f9,h8.other 0 (by decide),h7.regs 0,
      h6.other 0 (by decide),h5.other 0 (by decide),h4.other 0 (by decide),h3.other 0 (by decide),pa,
      h8.other 1 (by decide),h7.regs 1,h6.other 1 (by decide),h5.other 1 (by decide),h4.other 1 (by decide),
      h3.other 1 (by decide),h2.other 1 (by decide),h1.other 1 (by decide),cx,h9.regs 7,
      h8.other 7 (by decide),h7.regs 7,h6.val,h9.regs 6,h8.val,
      ccAtLeast f7,h6.other 0 (by decide),h5.other 0 (by decide),h4.other 0 (by decide),h3.other 0 (by decide),
      pa,h6.other 2 (by decide),h5.other 2 (by decide),h4.other 2 (by decide),h3.val,
      h2.other 2 (by decide),h1.other 2 (by decide),dx,h2.other 1 (by decide),h1.other 1 (by decide),
      cx,slotLast,h7.regs 7,h6.val,h7.regs 6,
      h6.other 6 (by decide),off]
    simp only [decide_eq_true_eq,Hybrid.frameOK,hb,↓reduceIte,LayoutConfig.slotRange]
    repeat' split
    all_goals first | rfl | omega

end Transfer
end JobChannel.HTTPS.Agent.Low
