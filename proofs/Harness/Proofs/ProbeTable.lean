import Harness.Proofs.PageWalk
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

variable {stop pos : Nat}

def needMask (write : Bool) : BitVec 32 := if write then 7 else 5

def pteHasPerm (mem : Ram) (who : Fin 16) (idx : Nat) (write : Bool) : Bool :=
  (memLoad mem (pte (homeOf who) idx) 32 &&& needMask write) == needMask write

theorem mergeLow8 (v : BitVec 8) (x : Word) : (mergeGPR 8 v x).setWidth 8 = v := by
  have h := X86Proofs.Refine.setWidth_mergeGPR (k := 8) (n := 8) v x (by decide) (by decide)
  rwa [BitVec.setWidth_eq] at h

theorem maskTest32 (v mask : BitVec 32) :
    decide (mask &&& ~~~v = 0) = ((v &&& mask) == mask) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have z := congrArg (fun x : BitVec 32 => x.getLsbD j) h
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,hj,decide_true,Bool.true_and,
      show (0 : BitVec 32).getLsbD j = false by simp] at z ⊢
    generalize v.getLsbD j = a, mask.getLsbD j = b at z ⊢
    cases a <;> cases b <;> first | rfl | contradiction
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have z := congrArg (fun x : BitVec 32 => x.getLsbD j) h
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,hj,decide_true,Bool.true_and,
      show (0 : BitVec 32).getLsbD j = false by simp] at z ⊢
    generalize v.getLsbD j = a, mask.getLsbD j = b at z ⊢
    cases a <;> cases b <;> first | rfl | contradiction

theorem checkStart (o : Ordinary r) (h : Reached r k root 0x207d01)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0) :
    LeafSteps r k (k+4) ∧ Reached r (k+4) root 0x207d0d ∧
    reg (stage r (k+4)) 7 = num who.val ∧
    reg (stage r (k+4)) 6 = buf ∧
    reg (stage r (k+4)) 2 = num stop ∧
    (reg (stage r (k+4)) 1).setWidth 32 = (if write then 1 else 0) ∧
    cc (stage r (k+4)) 4 = decide (buf.toNat < 2^32) := by
  have h1 := op207d01 o h
  have h2 := op207d04 o h1.dest
  obtain ⟨h3,f3⟩ := op207d07 o h2.dest
  obtain ⟨h4,f4⟩ := op207d0b o h3.dest
  refine ⟨((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))),h4.dest,?_,?_,?_,?_,?_⟩
  · rw [h4.val,lo,h3.other 7 (by decide),h2.other 7 (by decide),h1.other 7 (by decide),
      di,slotNarrow]
  · rw [h4.other 6 (by decide),h3.other 6 (by decide),h2.other 6 (by decide),h1.other 6 (by decide),si]
  · rw [h4.other 2 (by decide),h3.other 2 (by decide),h2.other 2 (by decide),h1.other 2 (by decide),dx]
  · rw [h4.other 1 (by decide),h3.other 1 (by decide),h2.other 1 (by decide),h1.other 1 (by decide),cx]
  · rw [cc,f4,←cc,f3,h2.val,
      h1.other 6 (by decide),si,decide_eq_decide.mpr (shr32_eq_zero_iff _)]

theorem checkCeiling (o : Ordinary r) (h : Reached r k root 0x207d0d)
    (di : reg (stage r k) 7 = num who.val) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (nz : cc (stage r k) 4 = false) (bd : stop < 2^64) :
    LeafSteps r k (k+3) ∧ Reached r (k+3) root 0x207d20 ∧
    reg (stage r (k+3)) 7 = num who.val ∧
    reg (stage r (k+3)) 6 = buf ∧
    reg (stage r (k+3)) 2 = num stop ∧
    (reg (stage r (k+3)) 1).setWidth 32 = (if write then 1 else 0) ∧
    cc (stage r (k+3)) 7 = decide (0x104000000 < stop) := by
  have h1 := cond32 o (p := 0x207d0d) h 4 0x96 false nz b207d0d (by decide)
  have h2 := op207d13 o h1.dest
  obtain ⟨h3,f3⟩ := op207d1d o h2.dest
  refine ⟨(((retainedLeaf h1).trans (changedLeaf h2 (by decide))).trans (retainedLeaf h3)),h3.dest,?_,?_,?_,?_,?_⟩
  · rw [h3.regs 7,h2.other 7 (by decide),h1.regs 7,di]
  · rw [h3.regs 6,h2.other 6 (by decide),h1.regs 6,si]
  · rw [h3.regs 2,h2.other 2 (by decide),h1.regs 2,dx]
  · rw [h3.regs 1,h2.other 1 (by decide),h1.regs 1,cx]
  · rw [cc,f3,greaterFlag,h2.val,h2.other 2 (by decide),
      h1.regs 2,dx,wordNat bd]
    rfl

theorem checkTable (o : Ordinary r) (h : Reached r k root 0x207d26)
    (di : reg (stage r k) 7 = num who.val) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (words : Row who (r.state k).cpu.external) :
    LeafSteps r k (k+8) ∧ Reached r (k+8) root 0x207d50 ∧
    reg (stage r (k+8)) 7 = ptBase who ∧
    reg (stage r (k+8)) 6 = buf ∧
    reg (stage r (k+8)) 2 = num stop ∧
    (reg (stage r (k+8)) 1).setWidth 32 = if write then 1 else 0 := by
  have h1 := op207d26 o h (by rw [di]; exact words.pml4Read)
  have h2 := op207d2e o h1.dest
  have pt : reg (stage r (k+2)) 8 = ptBase who := by
    rw [h2.val,h1.val,di,words.slotPml4]
    rfl
  have h3 := op207d35 o h2.dest
  have h4 := op207d38 o h3.dest
  have h5 := op207d3c o h4.dest
  have h6 := op207d46 o h5.dest
  obtain ⟨h7,f7⟩ := op207d49 o h6.dest
  have sel : cc (stage r (k+7)) 4 = true := by
    rw [f7,BitVec.and_self,h6.other 9 (by decide),h5.other 9 (by decide),h4.val,
        h3.val,pt,ptLow,decide_eq_true rfl]
  have h8 := op207d4c o h7.dest
  refine ⟨((((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (retainedLeaf h7)).trans (changedLeaf h8 (by decide))),h8.dest,?_,?_,?_,?_⟩
  · rw [h8.val,sel,ite_eq_left rfl,h7.regs 8,h6.other 8 (by decide),
      h5.other 8 (by decide),h4.other 8 (by decide),h3.other 8 (by decide),pt]
  · rw [h8.other 6 (by decide),h7.regs 6,h6.other 6 (by decide),h5.other 6 (by decide),h4.other 6 (by decide),
      h3.other 6 (by decide),h2.other 6 (by decide),h1.other 6 (by decide),si]
  · rw [h8.other 2 (by decide),h7.regs 2,h6.other 2 (by decide),h5.other 2 (by decide),h4.other 2 (by decide),
      h3.other 2 (by decide),h2.other 2 (by decide),h1.other 2 (by decide),dx]
  · rw [h8.other 1 (by decide),h7.regs 1,h6.other 1 (by decide),h5.other 1 (by decide),h4.other 1 (by decide),
      h3.other 1 (by decide),h2.other 1 (by decide),h1.other 1 (by decide),cx]

theorem checkMask (o : Ordinary r) (h : Reached r k root 0x207d50)
    (di : reg (stage r k) 7 = ptBase who) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (lt : buf.toNat < stop) (bd : stop < 2^64) :
    LeafSteps r k (k+11) ∧ Reached r (k+11) root 0x207d80 ∧
    reg (stage r (k+11)) 7 = ptBase who ∧
    reg (stage r (k+11)) 6 = pageStart buf ∧
    reg (stage r (k+11)) 2 = num stop ∧
    (reg (stage r (k+11)) 1).setWidth 32 = needMask write ∧
    reg (stage r (k+11)) 8 = 0xffffffff00000000 ∧
    reg (stage r (k+11)) 0 = 0 := by
  have h1 := op207d50 o h
  obtain ⟨h2,f2⟩ := op207d52 o h1.dest
  have flag : cc (stage r (k+2)) 5 = write := by
    rw [ccNotZero,f2,BitVec.and_self,lo,h1.other 1 (by decide),
        cx]
    cases write <;> rfl
  have h3 := op207d54 o h2.dest
  have h4 := op207d57 o h3.dest
  obtain ⟨h5,f5⟩ := op207d5e o h4.dest
  have start : reg (stage r (k+5)) 6 = pageStart buf := by
    rw [h5.regs 6,h4.val,h3.other 6 (by decide),h2.regs 6,h1.other 6 (by decide),
        si,pageMask]
  have less : cc (stage r (k+5)) 3 = false := by
    rw [ccAtLeast f5,←h5.regs 6,start,pageStart_nat,h4.other 2 (by decide),
        h3.other 2 (by decide),h2.regs 2,h1.other 2 (by decide),dx,wordNat bd]
    exact decide_eq_false (by omega)
  have h6 := cond32 o (p := 0x207d61) h5.dest 3 0x119 false less b207d61 (by decide)
  have h7 := op207d67 o h6.dest
  have h8 := op207d69 o h7.dest
  have h9 := op207d71 o h8.dest
  have h10 := op207d7b o h9.dest
  have h11 := op207d7d o h10.dest
  refine ⟨(((((((((((changedLeaf h1 (by decide)).trans (retainedLeaf h2)).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (retainedLeaf h5)).trans (retainedLeaf h6)).trans (changedLeaf h7 (by decide))).trans (changedLeaf h8 (by decide))).trans (changedLeaf h9 (by decide))).trans (changedLeaf h10 (by decide))).trans (retainedLeaf h11)),h11.dest,?_,?_,?_,?_,?_,?_⟩
  · rw [h11.regs 7,h10.other 7 (by decide),h9.other 7 (by decide),h8.other 7 (by decide),h7.other 7 (by decide),
      h6.regs 7,h5.regs 7,h4.other 7 (by decide),h3.other 7 (by decide),h2.regs 7,
      h1.other 7 (by decide),di]
  · rw [h11.regs 6,h10.other 6 (by decide),h9.other 6 (by decide),h8.other 6 (by decide),h7.other 6 (by decide),
      h6.regs 6,start]
  · rw [h11.regs 2,h10.other 2 (by decide),h9.other 2 (by decide),h8.other 2 (by decide),h7.other 2 (by decide),
      h6.regs 2,h5.regs 2,h4.other 2 (by decide),h3.other 2 (by decide),h2.regs 2,
      h1.other 2 (by decide),dx]
  · rw [h11.regs 1,h10.other 1 (by decide),h9.other 1 (by decide),h8.val,h7.val,
      h6.regs 1,h5.regs 1,h4.other 1 (by decide),h3.val,mergeLow8,
      flag,h6.regs 0,h5.regs 0,h4.other 0 (by decide),h3.other 0 (by decide),
      h2.regs 0,h1.val]
    cases write <;> rfl
  · rw [h11.regs 8,h10.other 8 (by decide),h9.val]
  · rw [h11.regs 0,h10.val]

end Transfer
end JobChannel.HTTPS.Agent.Low
