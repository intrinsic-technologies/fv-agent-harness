import Harness.Proofs.FaultOps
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

open VmClock (hugeSize)
variable {stop pos : Nat}

theorem hugeTop (who : Fin 16) :
    (num (hugeBytes who) + 0x200000000).toNat = hugeVaBase + hugeBytes who := by
  revert who
  decide +kernel

theorem hugeMaskAddr (v : Word) :
    v &&& 0xffffffffffe00000 = num (v.toNat / hugePageSize * hugePageSize) := by
  have hi := Nat.and_div_two_pow (a := v.toNat) (b := 0xffffffffffe00000) (n := 21)
  have lo := Nat.and_mod_two_pow (a := v.toNat) (b := 0xffffffffffe00000) (n := 21)
  rw [show 0xffffffffffe00000 / 2^21 = 2^43-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at hi
  rw [show 0xffffffffffe00000 % 2^21 = 0 by decide,Nat.and_zero] at lo
  apply BitVec.eq_of_toNat_eq
  unfold hugePageSize
  rw [BitVec.toNat_and,wordNat (by omega)]
  change (v.toNat &&& 0xffffffffffe00000) = v.toNat / 2097152 * 2097152
  omega

theorem hugeTestAddr (hh : hugeVa who pos) :
    c6iMetalLayout.slotPml4 who + 0x23000 +
      ((num (pos/hugePageSize*hugePageSize) + 0xfffffffe00000000) >>> 18) =
        Hybrid.entryAddr who pos := by
  rw [Hybrid.entryAddr,ite_eq_right (Hybrid.huge_not_base hh)]
  apply congrArg (c6iMetalLayout.slotPml4 who + (0x23000 : Word) + ·)
  have lo := hh.1
  have hi := Nat.lt_of_lt_of_le (Hybrid.huge_index.mp hh).2 (Hybrid.hugePages_le who)
  unfold hugeVaBase hugePageSize at *
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add,
    wordNat (by omega),BitVec.toNat_ofNat]
  change ((pos / 2097152 * 2097152 + 18446744065119617024) % 2^64) / 2^18 =
    (8*((pos-8589934592)/2097152)) % 2^64
  omega

theorem hugeBounds (o : Ordinary r) (h : Reached r k root 0x207da9)
    (di : reg (stage r k) 7 = num who.val) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (size : SizeWord who (r.state k).cpu.external) :
    LeafSteps r k (k+14) ∧ Reached r (k+14) root 0x207df1 ∧
    reg (stage r (k+14)) 7 = num who.val ∧
    reg (stage r (k+14)) 6 = buf ∧
    reg (stage r (k+14)) 2 = num stop ∧
    (reg (stage r (k+14)) 1).setWidth 32 = (if write then 1 else 0) ∧
    reg (stage r (k+14)) 0 = 0xfffffffffffffff2 ∧
    reg (stage r (k+14)) 9 = num (hugeBytes who) + 0x200000000 ∧
    cc (stage r (k+14)) 2 = decide (buf.toNat < hugeVaBase) := by
  have h1 := op207da9 o h
  have sz := size.keep (mem' := (r.state (k+1)).cpu.external) (fun x lo => h1.still.frame x (by omega))
  have h2 := op207db3 o h1.dest (by rw [h1.other 7 (by decide),di]; exact sz.read)
  have val : reg (stage r (k+2)) 0 = num (c6iMetalLayout.slotSize who) := by
    rw [h2.val,h1.other 7 (by decide),di,sz.size]
  have h3 := op207dbb o h2.dest
  obtain ⟨h4,f4⟩ := op207dbe o h3.dest
  have big : cc (stage r (k+4)) 2 = false := by
    rw [ccBelow f4,h3.other 0 (by decide),val]
    exact decide_eq_false (Nat.not_lt.mpr (hugeSize who).1)
  have h5 := cond8 o (p := 0x207dc4) h4.dest 2 0x21 false big b207dc4 (by decide)
  have h6 := op207dc6 o h5.dest
  have h7 := op207dcc o h6.dest
  obtain ⟨h8,f8⟩ := op207dd0 o h7.dest
  obtain ⟨h9,f9⟩ := op207dd6 o h8.dest
  have h10 := op207ddc o h9.dest
  have pages : reg (stage r (k+10)) 9 = num (Hybrid.hugePages who) := by
    rw [h10.val,cc,f9,f8,condHolds_2,
        Refine.cmpSpec_CF,h9.other 0 (by decide),h8.regs 0,h9.val,h7.val,
        h6.val,h5.regs 0,h4.regs 0,h3.other 0 (by decide),val]
    simp only [decide_eq_true_eq]
    exact (hugeSize who).2.1
  have h11 := op207de0 o h10.dest
  have h12 := op207de4 o h11.dest
  have h13 := op207de7 o h12.dest
  obtain ⟨h14,f14⟩ := op207dee o h13.dest
  refine ⟨((((((((((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (retainedLeaf h4)).trans (retainedLeaf h5)).trans (changedLeaf h6 (by decide))).trans (changedLeaf h7 (by decide))).trans (retainedLeaf h8)).trans (changedLeaf h9 (by decide))).trans (changedLeaf h10 (by decide))).trans (changedLeaf h11 (by decide))).trans (changedLeaf h12 (by decide))).trans (changedLeaf h13 (by decide))).trans (retainedLeaf h14)),h14.dest,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h14.regs 7,h13.other 7 (by decide),h12.other 7 (by decide),h11.other 7 (by decide),h10.other 7 (by decide),
      h9.other 7 (by decide),h8.regs 7,h7.other 7 (by decide),h6.other 7 (by decide),h5.regs 7,
      h4.regs 7,h3.other 7 (by decide),h2.other 7 (by decide),h1.other 7 (by decide),di]
  · rw [h14.regs 6,h13.other 6 (by decide),h12.other 6 (by decide),h11.other 6 (by decide),h10.other 6 (by decide),
      h9.other 6 (by decide),h8.regs 6,h7.other 6 (by decide),h6.other 6 (by decide),h5.regs 6,
      h4.regs 6,h3.other 6 (by decide),h2.other 6 (by decide),h1.other 6 (by decide),si]
  · rw [h14.regs 2,h13.other 2 (by decide),h12.other 2 (by decide),h11.other 2 (by decide),h10.other 2 (by decide),
      h9.other 2 (by decide),h8.regs 2,h7.other 2 (by decide),h6.other 2 (by decide),h5.regs 2,
      h4.regs 2,h3.other 2 (by decide),h2.other 2 (by decide),h1.other 2 (by decide),dx]
  · rw [h14.regs 1,h13.other 1 (by decide),h12.other 1 (by decide),h11.other 1 (by decide),h10.other 1 (by decide),
      h9.other 1 (by decide),h8.regs 1,h7.other 1 (by decide),h6.other 1 (by decide),h5.regs 1,
      h4.regs 1,h3.other 1 (by decide),h2.other 1 (by decide),h1.other 1 (by decide),cx]
  · rw [h14.regs 0,h13.val]
  · rw [h14.regs 9,h13.other 9 (by decide),h12.val,h11.val,pages,
      h11.other 8 (by decide),h10.other 8 (by decide),h9.other 8 (by decide),h8.regs 8,h7.other 8 (by decide),
      h6.other 8 (by decide),h5.regs 8,h4.regs 8,h3.other 8 (by decide),h2.other 8 (by decide),
      h1.val]
    exact congrArg (· + (0x200000000 : Word)) (hugeSize who).2.2
  · rw [ccBelow f14,h13.other 6 (by decide),h12.other 6 (by decide),h11.other 6 (by decide),h10.other 6 (by decide),
      h9.other 6 (by decide),h8.regs 6,h7.other 6 (by decide),h6.other 6 (by decide),h5.regs 6,
      h4.regs 6,h3.other 6 (by decide),h2.other 6 (by decide),h1.other 6 (by decide),si,
      h13.other 8 (by decide),h12.other 8 (by decide),h11.other 8 (by decide),h10.other 8 (by decide),h9.other 8 (by decide),
      h8.regs 8,h7.other 8 (by decide),h6.other 8 (by decide),h5.regs 8,h4.regs 8,
      h3.other 8 (by decide),h2.other 8 (by decide),h1.val]
    rfl

theorem hugeCeiling (o : Ordinary r) (h : Reached r k root 0x207df1)
    (di : reg (stage r k) 7 = num who.val) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (ax : reg (stage r k) 0 = 0xfffffffffffffff2)
    (limit : reg (stage r k) 9 = num (hugeBytes who) + 0x200000000)
    (ok : cc (stage r k) 2 = false) (bd : stop < 2^64) :
    LeafSteps r k (k+2) ∧ Reached r (k+2) root 0x207dfa ∧
    reg (stage r (k+2)) 7 = num who.val ∧
    reg (stage r (k+2)) 6 = buf ∧
    reg (stage r (k+2)) 2 = num stop ∧
    (reg (stage r (k+2)) 1).setWidth 32 = (if write then 1 else 0) ∧
    reg (stage r (k+2)) 0 = 0xfffffffffffffff2 ∧
    cc (stage r (k+2)) 2 = decide (hugeVaBase + hugeBytes who < stop) := by
  have h1 := cond32 o (p := 0x207df1) h 2 0x8d false ok b207df1 (by decide)
  obtain ⟨h2,f2⟩ := op207df7 o h1.dest
  refine ⟨((retainedLeaf h1).trans (retainedLeaf h2)),h2.dest,?_,?_,?_,?_,?_,?_⟩
  · rw [h2.regs 7,h1.regs 7,di]
  · rw [h2.regs 6,h1.regs 6,si]
  · rw [h2.regs 2,h1.regs 2,dx]
  · rw [h2.regs 1,h1.regs 1,cx]
  · rw [h2.regs 0,h1.regs 0,ax]
  · rw [ccBelow f2,h1.regs 9,limit,hugeTop,h1.regs 2,
      dx,wordNat bd]

theorem hugeTable (o : Ordinary r) (h : Reached r k root 0x207e00)
    (di : reg (stage r k) 7 = num who.val) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (ax : reg (stage r k) 0 = 0xfffffffffffffff2)
    (words : Row who (r.state k).cpu.external) :
    LeafSteps r k (k+7) ∧ Reached r (k+7) root 0x207e2c ∧
    reg (stage r (k+7)) 7 = c6iMetalLayout.slotPml4 who + 0x23000 ∧
    reg (stage r (k+7)) 6 = buf ∧
    reg (stage r (k+7)) 2 = num stop ∧
    (reg (stage r (k+7)) 1).setWidth 32 = (if write then 1 else 0) ∧
    reg (stage r (k+7)) 0 = 0xfffffffffffffff2 := by
  have h1 := op207e00 o h (by rw [di]; exact words.pml4Read)
  have h2 := op207e08 o h1.dest
  have pt : reg (stage r (k+2)) 8 = c6iMetalLayout.slotPml4 who + 0x23000 := by
    rw [h2.val,h1.val,di,words.slotPml4]
  have h3 := op207e0f o h2.dest
  obtain ⟨h4,f4⟩ := op207e12 o h3.dest
  obtain ⟨h5,f5⟩ := op207e16 o h4.dest
  obtain ⟨h6,f6⟩ := op207e20 o h5.dest
  have sel : cc (stage r (k+6)) 4 = true := by
    rw [cc,f6,f5,←cc,f4,h3.val,pt,hugePtLow,decide_eq_true rfl]
  have h7 := op207e28 o h6.dest
  refine ⟨(((((((changedLeaf h1 (by decide)).trans (changedLeaf h2 (by decide))).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (changedLeaf h5 (by decide))).trans (changedLeaf h6 (by decide))).trans (changedLeaf h7 (by decide))),h7.dest,?_,?_,?_,?_,?_⟩
  · rw [h7.val,sel,ite_eq_left rfl,h6.other 8 (by decide),h5.other 8 (by decide),
      h4.other 8 (by decide),h3.other 8 (by decide),pt]
  · rw [h7.other 6 (by decide),h6.other 6 (by decide),h5.other 6 (by decide),h4.other 6 (by decide),h3.other 6 (by decide),
      h2.other 6 (by decide),h1.other 6 (by decide),si]
  · rw [h7.other 2 (by decide),h6.other 2 (by decide),h5.other 2 (by decide),h4.other 2 (by decide),h3.other 2 (by decide),
      h2.other 2 (by decide),h1.other 2 (by decide),dx]
  · rw [h7.other 1 (by decide),h6.other 1 (by decide),h5.other 1 (by decide),h4.other 1 (by decide),h3.other 1 (by decide),
      h2.other 1 (by decide),h1.other 1 (by decide),cx]
  · rw [h7.other 0 (by decide),h6.other 0 (by decide),h5.other 0 (by decide),h4.other 0 (by decide),h3.other 0 (by decide),
      h2.other 0 (by decide),h1.other 0 (by decide),ax]

theorem hugeSetup (o : Ordinary r) (h : Reached r k root 0x207e2c)
    (di : reg (stage r k) 7 = c6iMetalLayout.slotPml4 who + 0x23000) (si : reg (stage r k) 6 = buf)
    (dx : reg (stage r k) 2 = num stop)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (ax : reg (stage r k) 0 = 0xfffffffffffffff2)
    (lt : buf.toNat < stop) (bd : stop < 2^64) :
    LeafSteps r k (k+10) ∧ Reached r (k+10) root 0x207e60 ∧
    reg (stage r (k+10)) 7 = c6iMetalLayout.slotPml4 who + 0x23000 ∧
    reg (stage r (k+10)) 6 = num (buf.toNat / hugePageSize * hugePageSize) ∧
    reg (stage r (k+10)) 2 = num stop ∧
    (reg (stage r (k+10)) 1).setWidth 32 = hugeMask write ∧
    reg (stage r (k+10)) 8 = 0xfffffffe00000000 ∧
    reg (stage r (k+10)) 0 = 0xfffffffffffffff2 := by
  have h1 := op207e2c o h
  obtain ⟨h2,f2⟩ := op207e2f o h1.dest
  have flag : cc (stage r (k+2)) 5 = write := by
    rw [ccNotZero,f2,BitVec.and_self,lo,h1.other 1 (by decide),
        cx]
    cases write <;> rfl
  have h3 := op207e31 o h2.dest
  have h4 := op207e34 o h3.dest
  obtain ⟨h5,f5⟩ := op207e3b o h4.dest
  have start : reg (stage r (k+5)) 6 = num (buf.toNat / hugePageSize * hugePageSize) := by
    rw [h5.regs 6,h4.val,h3.other 6 (by decide),h2.regs 6,h1.other 6 (by decide),
        si,hugeMaskAddr]
  have less : cc (stage r (k+5)) 3 = false := by
    unfold hugePageSize at start
    rw [ccAtLeast f5,←h5.regs 6,start,wordNat (by omega),h4.other 2 (by decide),
        h3.other 2 (by decide),h2.regs 2,h1.other 2 (by decide),dx,wordNat bd]
    exact decide_eq_false (by omega)
  have h6 := cond8 o (p := 0x207e3e) h5.dest 3 0x40 false less b207e3e (by decide)
  have h7 := op207e40 o h6.dest
  have h8 := op207e43 o h7.dest
  have h9 := op207e4b o h8.dest
  have h10 := op207e55 o h9.dest
  refine ⟨((((((((((changedLeaf h1 (by decide)).trans (retainedLeaf h2)).trans (changedLeaf h3 (by decide))).trans (changedLeaf h4 (by decide))).trans (retainedLeaf h5)).trans (retainedLeaf h6)).trans (changedLeaf h7 (by decide))).trans (changedLeaf h8 (by decide))).trans (changedLeaf h9 (by decide))).trans (retainedLeaf h10)),h10.dest,?_,?_,?_,?_,?_,?_⟩
  · rw [h10.regs 7,h9.other 7 (by decide),h8.other 7 (by decide),h7.other 7 (by decide),h6.regs 7,
      h5.regs 7,h4.other 7 (by decide),h3.other 7 (by decide),h2.regs 7,h1.other 7 (by decide),
      di]
  · rw [h10.regs 6,h9.other 6 (by decide),h8.other 6 (by decide),h7.other 6 (by decide),h6.regs 6,
      start]
  · rw [h10.regs 2,h9.other 2 (by decide),h8.other 2 (by decide),h7.other 2 (by decide),h6.regs 2,
      h5.regs 2,h4.other 2 (by decide),h3.other 2 (by decide),h2.regs 2,h1.other 2 (by decide),
      dx]
  · rw [h10.regs 1,h9.other 1 (by decide),h8.val,h7.val,h6.regs 1,
      h5.regs 1,h4.other 1 (by decide),h3.val,mergeLow8,flag,
      h6.regs 8,h5.regs 8,h4.other 8 (by decide),h3.other 8 (by decide),h2.regs 8,
      h1.val]
    cases write <;> rfl
  · rw [h10.regs 8,h9.val]
  · rw [h10.regs 0,h9.other 0 (by decide),h8.other 0 (by decide),h7.other 0 (by decide),h6.regs 0,
      h5.regs 0,h4.other 0 (by decide),h3.other 0 (by decide),h2.regs 0,h1.other 0 (by decide),
      ax]

end Transfer
end JobChannel.HTTPS.Agent.Low
