import Harness.Proofs.HybridSmall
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

open VmClock (hugeSize hugeIndex hugeBaseTest hugeDisplacement hugeBelow availablePages)
theorem leafHugeRange (o : Ordinary r) (h : Reached r k root 0x207c3b)
    (idx : reg (stage r k) 0 = num who.val)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va)
    (high : hugeVaBase ≤ va.toNat) :
    LeafSteps r k (k+11) ∧ Reached r (k+11) root 0x207c81 ∧
    reg (stage r (k+11)) 0 = num who.val ∧
    reg (stage r (k+11)) 1 = c6iMetalLayout.slotBase who ∧
    reg (stage r (k+11)) 2 = num (c6iMetalLayout.slotSize who) ∧
    reg (stage r (k+11)) 6 = va ∧
    reg (stage r (k+11)) 7 = num (hugeIndex va) ∧
    cc (stage r (k+11)) 3 = decide (¬ hugeVa who va.toNat) := by
  have h1 := op207c3b o h
  have h2 := op207c45 o h1.dest
  have h3 := op207c48 o h2.dest
  obtain ⟨h4,f4⟩ := op207c4c o h3.dest
  have large : cc (stage r (k+4)) 3 = true := by
    rw [ccAtLeast f4,h3.other 2 (by decide),h2.other 2 (by decide),h1.other 2 (by decide),dx]
    exact decide_eq_true (hugeSize who).1
  have h5 := cond8 o (p := 0x207c53) h4.dest 3 0xd true large b207c53 (by decide)
  have h6 := op207c62 o h5.dest
  have h7 := op207c69 o h6.dest
  obtain ⟨h8,f8⟩ := op207c6d o h7.dest
  obtain ⟨h9,f9⟩ := op207c74 o h8.dest
  have h10 := op207c7a o h9.dest
  obtain ⟨h11,f11⟩ := op207c7e o h10.dest
  have pages : reg (stage r (k+11)) 8 = num (Hybrid.hugePages who) := by
    rw [h11.regs 8,h10.val,cc,f9,f8,
        condHolds_2,Refine.cmpSpec_CF,h9.other 9 (by decide),h8.regs 9,h9.val,
        h7.val,h6.val,h5.regs 2,h4.regs 2,h3.other 2 (by decide),
        h2.other 2 (by decide),h1.other 2 (by decide),dx]
    simp only [decide_eq_true_eq]
    exact (hugeSize who).2.1
  have index : reg (stage r (k+11)) 7 = num (hugeIndex va) := by
    rw [h11.regs 7,h10.other 7 (by decide),h9.other 7 (by decide),h8.regs 7,h7.other 7 (by decide),
        h6.other 7 (by decide),h5.regs 7,h4.regs 7,h3.val,h2.val,
        h1.val,h1.other 6 (by decide),si,BitVec.add_comm,hugeDisplacement high]
    rfl
  refine ⟨(((((((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (retainedLeaf h4)).trans (retainedLeaf h5)).trans (changedLeaf h6 (by decide))).trans (changedLeaf h7 (by decide))).trans (retainedLeaf h8)).trans (changedLeaf h9 (by decide))).trans (changedLeaf h10 (by decide))).trans (retainedLeaf h11)),h11.dest,?_,?_,?_,?_,?_,?_⟩
  · rw [h11.regs 0,h10.other 0 (by decide),h9.other 0 (by decide),h8.regs 0,h7.other 0 (by decide),
      h6.other 0 (by decide),h5.regs 0,h4.regs 0,h3.other 0 (by decide),h2.other 0 (by decide),
      h1.other 0 (by decide),idx]
  · rw [h11.regs 1,h10.other 1 (by decide),h9.other 1 (by decide),h8.regs 1,h7.other 1 (by decide),
      h6.other 1 (by decide),h5.regs 1,h4.regs 1,h3.other 1 (by decide),h2.other 1 (by decide),
      h1.other 1 (by decide),cx]
  · rw [h11.regs 2,h10.other 2 (by decide),h9.other 2 (by decide),h8.regs 2,h7.other 2 (by decide),
      h6.other 2 (by decide),h5.regs 2,h4.regs 2,h3.other 2 (by decide),h2.other 2 (by decide),
      h1.other 2 (by decide),dx]
  · rw [h11.regs 6,h10.other 6 (by decide),h9.other 6 (by decide),h8.regs 6,h7.other 6 (by decide),
      h6.other 6 (by decide),h5.regs 6,h4.regs 6,h3.other 6 (by decide),h2.other 6 (by decide),
      h1.other 6 (by decide),si]
  · exact index
  · rw [ccAtLeast f11,←h11.regs 7,←h11.regs 8,index,pages]
    apply decide_eq_decide.mpr
    rw [←Nat.not_lt,num,num,hugeBelow,Hybrid.huge_index,and_iff_right high]
    rfl

theorem leafHugeRead (o : Ordinary r) (h : Reached r k root 0x207c83)
    (idx : reg (stage r k) 0 = num who.val)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va)
    (di : reg (stage r k) 7 = num (hugeIndex va))
    (words : Row who (r.state k).cpu.external) (hh : hugeVa who va.toNat)
    (page : Backed (r.state k).cpu.external (Hybrid.entryAddr who va.toNat) 8) :
    LeafSteps r k (k+11) ∧ Reached r (k+11) root 0x207cb9 ∧
    reg (stage r (k+11)) 7 = entryWord (r.state k).cpu.external who va ∧
    reg (stage r (k+11)) 1 = c6iMetalLayout.slotBase who ∧
    reg (stage r (k+11)) 2 = num (c6iMetalLayout.slotSize who) ∧
    reg (stage r (k+11)) 6 = va ∧
    cc (stage r (k+11)) 4 = decide (Hybrid.permitted va.toNat (entryWord (r.state k).cpu.external who va)) := by
  have h1 := op207c83 o h (by rw [idx]; exact words.pml4Read)
  have h2 := op207c8b o h1.dest
  have pt : reg (stage r (k+2)) 8 = c6iMetalLayout.slotPml4 who + 0x23000 := by
    rw [h2.val,h1.val,idx,words.slotPml4]
  have h3 := op207c92 o h2.dest
  obtain ⟨h4,f4⟩ := op207c95 o h3.dest
  obtain ⟨h5,f5⟩ := op207c99 o h4.dest
  obtain ⟨h6,f6⟩ := op207ca3 o h5.dest
  have sel : cc (stage r (k+6)) 4 = true := by
    rw [cc,f6,f5,←cc,f4,
        h3.val,pt,hugePtLow,decide_eq_true rfl]
  have h7 := op207cab o h6.dest
  have addr : reg (stage r (k+7)) 0 + (reg (stage r (k+7)) 7 <<< 3) + 0 = Hybrid.entryAddr who va.toNat := by
    rw [h7.val,sel,ite_eq_left rfl,h6.other 8 (by decide),h5.other 8 (by decide),
        h4.other 8 (by decide),h3.other 8 (by decide),pt,h7.other 7 (by decide),h6.other 7 (by decide),
        h5.other 7 (by decide),h4.other 7 (by decide),h3.other 7 (by decide),h2.other 7 (by decide),h1.other 7 (by decide),
        di]
    exact hugeEntry hh
  have move := entryMove (who := who) (.inr hh) (((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (changedLeaf h7 (by decide))).still.high.ram
  have h8 := op207caf o h7.dest (by rw [addr]; exact move.2 page)
  have val : reg (stage r (k+8)) 7 = entryWord (r.state k).cpu.external who va := by
    rw [h8.val,addr,entryWord,←ramReadU64_eq_memLoad,move.1]
  have h9 := op207cb3 o h8.dest
  have h10 := op207cb5 o h9.dest
  obtain ⟨h11,f11⟩ := op207cb7 o h10.dest
  refine ⟨(((((((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (changedLeaf h7 (by decide))).trans (changedLeaf h8 (by decide))).trans (changedLeaf h9 (by decide))).trans (changedLeaf h10 (by decide))).trans (retainedLeaf h11)),h11.dest,?_,?_,?_,?_,?_⟩
  · rw [h11.regs 7,h10.other 7 (by decide),h9.other 7 (by decide),val]
  · rw [h11.regs 1,h10.other 1 (by decide),h9.other 1 (by decide),h8.other 1 (by decide),h7.other 1 (by decide),
      h6.other 1 (by decide),h5.other 1 (by decide),h4.other 1 (by decide),h3.other 1 (by decide),h2.other 1 (by decide),
      h1.other 1 (by decide),cx]
  · rw [h11.regs 2,h10.other 2 (by decide),h9.other 2 (by decide),h8.other 2 (by decide),h7.other 2 (by decide),
      h6.other 2 (by decide),h5.other 2 (by decide),h4.other 2 (by decide),h3.other 2 (by decide),h2.other 2 (by decide),
      h1.other 2 (by decide),dx]
  · rw [h11.regs 6,h10.other 6 (by decide),h9.other 6 (by decide),h8.other 6 (by decide),h7.other 6 (by decide),
      h6.other 6 (by decide),h5.other 6 (by decide),h4.other 6 (by decide),h3.other 6 (by decide),h2.other 6 (by decide),
      h1.other 6 (by decide),si]
  · rw [f11,h10.val,lo,h9.val,trim32,
      lo,val,decide_eq_decide.mpr (hugePerm hh _)]

theorem leafHugeLower (o : Ordinary r) (h : Reached r k root 0x207cc5)
    (di : reg (stage r k) 7 = e)
    (ax : reg (stage r k) 0 = 0)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) :
    LeafSteps r k (k+4) ∧ Reached r (k+4) root 0x207cdc ∧
    reg (stage r (k+4)) 7 = cr3PhysAddr e ∧
    reg (stage r (k+4)) 0 = 0 ∧
    reg (stage r (k+4)) 1 = c6iMetalLayout.slotBase who ∧
    reg (stage r (k+4)) 2 = num (c6iMetalLayout.slotSize who) ∧
    reg (stage r (k+4)) 6 = va ∧
    cc (stage r (k+4)) 2 = decide ((cr3PhysAddr e).toNat <
      (c6iMetalLayout.slotBase who).toNat + userWindowSize) := by
  have h1 := op207cc5 o h
  have h2 := op207ccf o h1.dest
  have h3 := op207cd2 o h2.dest
  obtain ⟨h4,f4⟩ := op207cd9 o h3.dest
  have phys : reg (stage r (k+4)) 7 = cr3PhysAddr e := by
    rw [h4.regs 7,h3.other 7 (by decide),h2.val,h1.other 7 (by decide),di,
        h1.val]
    rfl
  refine ⟨((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (retainedLeaf h4)),h4.dest,?_,?_,?_,?_,?_,?_⟩
  · exact phys
  · rw [h4.regs 0,h3.other 0 (by decide),h2.other 0 (by decide),h1.other 0 (by decide),ax]
  · rw [h4.regs 1,h3.other 1 (by decide),h2.other 1 (by decide),h1.other 1 (by decide),cx]
  · rw [h4.regs 2,h3.other 2 (by decide),h2.other 2 (by decide),h1.other 2 (by decide),dx]
  · rw [h4.regs 6,h3.other 6 (by decide),h2.other 6 (by decide),h1.other 6 (by decide),si]
  · rw [ccBelow f4,←h4.regs 7,phys,h3.val,h2.other 1 (by decide),
      h1.other 1 (by decide),cx,slotFirst]

theorem leafHugeUpper (o : Ordinary r) (h : Reached r k root 0x207cde)
    (di : reg (stage r k) 7 = cr3PhysAddr e)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) :
    LeafSteps r k (k+3) ∧ Reached r (k+3) root 0x207ceb ∧
    reg (stage r (k+3)) 7 = cr3PhysAddr e ∧
    reg (stage r (k+3)) 6 = va ∧
    cc (stage r (k+3)) 6 = decide ((cr3PhysAddr e).toNat + hugePageSize ≤
      (c6iMetalLayout.slotBase who).toNat + c6iMetalLayout.slotSize who) := by
  have h1 := op207cde o h
  have h2 := op207ce5 o h1.dest
  obtain ⟨h3,f3⟩ := op207ce8 o h2.dest
  refine ⟨(((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (retainedLeaf h3)),h3.dest,?_,?_,?_⟩
  · rw [h3.regs 7,h2.other 7 (by decide),h1.other 7 (by decide),di]
  · rw [h3.regs 6,h2.other 6 (by decide),h1.other 6 (by decide),si]
  · rw [cc,f3,belowOrEqual,h2.other 0 (by decide),h1.val,
      di,hugeEnd,h2.val,h1.other 2 (by decide),dx,
      h1.other 1 (by decide),cx,slotLast]

end Transfer
end JobChannel.HTTPS.Agent.Low
