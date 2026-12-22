import Harness.Proofs.DispatchOps
import Harness.Proofs.TrapOps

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

open X86Proofs.VM Loop
namespace Dispatch
open Transfer
open Pipes (Over Static Above Area Region Window Frames Waits)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret tfPtr : Word} {slot : Fin 16}

def TfBacked (mem : Ram) (base : Word) : Prop :=
  0x1200000 ≤ base.toNat ∧ base.toNat + 176 ≤ 0x1600000 ∧
  ∀ i < 22, Backed mem (base + num (8 * i)) 8

def ProcTfWritable (mem : Ram) (slot : Fin 16) : Prop :=
  ∀ i < 22, Writable mem (tfWord slot i) 8

theorem TfBacked.grow (h : TfBacked (r.state k).cpu.external tfPtr)
    (fl : Flow r k l (DispatchMask sp slot)) (disj : sp.toNat ≤ tfPtr.toNat) :
    TfBacked (r.state l).cpu.external tfPtr := by
  have hlo := h.1; have hhi := h.2.1
  refine ⟨hlo, hhi, fun i hi => ?_⟩
  have orig := h.2.2 i hi
  have addr : (tfPtr + num (8 * i)).toNat = tfPtr.toNat + 8 * i := by
    have := Pipes.small_add (a := tfPtr) (i := 8 * i) (by omega)
    simpa [num] using this
  refine ⟨orig.lo, orig.hi, fun j hj => ?_⟩
  have byteAddr : (tfPtr + num (8 * i) + BitVec.ofNat 64 j).toNat = tfPtr.toNat + 8 * i + j := by
    have := Pipes.small_add (a := tfPtr + num (8 * i)) (i := j) (by omega)
    omega
  rw [fl.frame _ (.inl (by omega)) (by
    rintro (hs | hp)
    · have := hs.2; omega
    · exact hp.offStack (by omega))]
  exact orig.live j hj

theorem TfBacked.wordEq (h : TfBacked (r.state k).cpu.external tfPtr)
    (fl : Flow r k l (DispatchMask sp slot)) (disj : sp.toNat ≤ tfPtr.toNat)
    (hi : i < 22) :
    memLoad (r.state l).cpu.external (tfPtr + num (8 * i)) 64 =
    memLoad (r.state k).cpu.external (tfPtr + num (8 * i)) 64 := by
  have hlo := h.1; have hhi := h.2.1
  have addr : (tfPtr + num (8 * i)).toNat = tfPtr.toNat + 8 * i := by
    have := Pipes.small_add (a := tfPtr) (i := 8 * i) (by omega)
    simpa [num] using this
  apply memLoad_congr
  intro j hj
  have byteAddr : (tfPtr + num (8 * i) + BitVec.ofNat 64 j).toNat = tfPtr.toNat + 8 * i + j := by
    have := Pipes.small_add (a := tfPtr + num (8 * i)) (i := j) (by omega)
    omega
  simp only [memByte, PhysicalMemory.read]
  rw [fl.frame _ (.inl (by omega)) (by
    rintro (hs | hp)
    · have := hs.2; omega
    · exact hp.offStack (by omega))]

theorem ProcTfWritable.grow (h : ProcTfWritable (r.state k).cpu.external slot)
    (fl : Flow r k l (DispatchMask sp slot)) :
    ProcTfWritable (r.state l).cpu.external slot := by
  intro i hi
  have orig := h i hi
  have wb := tfWord_val slot hi
  have fb := tfBase_val slot
  have sl := slot.isLt
  refine ⟨⟨orig.toBacked.lo, orig.toBacked.hi, fun j hj => ?_⟩, orig.safe⟩
  have ba := Pipes.small_add (a := tfWord slot i) (i := j) (by omega)
  exact fl.live _ (.inl (by omega)) (orig.toBacked.live j hj)

theorem saveTfStep (o : Ordinary r) (h : Reached r k root 0x2020c0)
    (rdi : reg (stage r k) 7 = Roles.procAddr slot)
    (rsi : reg (stage r k) 6 = tfPtr)
    (rax : reg (stage r k) 0 = num i)
    (hi : i < 22)
    (src : TfBacked (r.state k).cpu.external tfPtr)
    (dst : ProcTfWritable (r.state k).cpu.external slot) :
    Reached r (k+5) root (if i + 1 < 22 then 0x2020c0 else 0x2020d5) ∧
    reg (stage r (k+5)) 0 = num (i + 1) ∧
    (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k+5)) j = reg (stage r k) j) ∧
    Flow r k (k+5) (TfWrite slot) ∧
    memLoad (r.state (k+5)).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfPtr + num (8 * i)) 64 ∧
    (∀ j < 22, j ≠ i →
      memLoad (r.state (k+5)).cpu.external (tfWord slot j) 64 =
      memLoad (r.state k).cpu.external (tfWord slot j) 64) := by
  have hShift : (num i : Word) <<< 3 = num (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [num, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have s1 := load64Step o h 0x48 (by decide) 1 (.sib 6 (some 0) 3 .none) (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r k) 6 + (reg (stage r k) 0 <<< 3) + 0 = _
        rw [rsi, rax, hShift]; exact BitVec.add_zero _)
    (src.2.2 i hi)
  have fb := tfBase_val slot
  have wb := tfWord_val slot hi
  have sl := slot.isLt
  have hDstAddr : reg (stage r (k+1)) 7 + (reg (stage r (k+1)) 0 <<< 3) + 0x200 = tfWord slot i := by
    rw [s1.other 7 (by decide), s1.other 0 (by decide), rdi, rax, hShift]
    unfold tfWord tfBase
    rw [BitVec.add_assoc, BitVec.add_comm (num (8 * i)) 0x200, ←BitVec.add_assoc]
  have wr1 : Writable (r.state (k+1)).cpu.external (tfWord slot i) 8 := by
    have orig := dst i hi
    refine ⟨⟨orig.toBacked.lo, orig.toBacked.hi, fun j hj => ?_⟩, orig.safe⟩
    have ba := Pipes.small_add (a := tfWord slot i) (i := j) (by omega)
    rw [s1.still.frame _ (by omega)]
    exact orig.toBacked.live j hj
  obtain ⟨h2, reg2, fl2, after2⟩ := store64Step (P := TfWrite slot) o s1.dest 0x48 (by decide) 1
    (.sib 7 (some 0) 3 (.d32 0x200)) (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+1)) 7 + (reg (stage r (k+1)) 0 <<< 3) + 0x200 = _; exact hDstAddr)
    wr1 (by omega)
    (fun j hj => by
      have ba := Pipes.small_add (a := tfWord slot i) (i := j) (by omega)
      exact ⟨by omega, by omega⟩)
  letI := binding r (k+2)
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t3, step3, e3⟩ := plain h2 0x2020cf
    (inc_r64_effect_step 0x2020cc 0x48 0xc0 (by decide) rfl rfl)
    (inc_r64_effect_exact 0x2020cc 0x48 0xc0 (by decide) rfl rfl)
    h2.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have s3 : Changed r (k+2) root 0x2020cf 0 (reg (stage r (k+2)) 0 + 1) :=
    Fetched.change step3 o e3.writes (fun j ne =>
      e3.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .flags, .rip]; simp; exact ne) rfl)
  obtain ⟨s4, fl4⟩ := cmp64Imm8Step o s3.dest 0x48 0xf8 0x16 (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have hr0 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xf8) = 0 := by decide
  have hr1 : gprNumber 0 (rexR (UInt8.toBitVec 0x48)) 1 = 1 := by decide
  have nextRax : reg (stage r (k+3)) 0 = num (i + 1) := by
    rw [s3.val, reg2 0, s1.other 0 (by decide), rax, num_inc]
  have hCond : cc (stage r (k+4)) 5 = decide (i + 1 < 22) := by
    rw [cc, fl4, hr0, condHolds_5, cmpSpec_ZF, nextRax]
    have h1 : (num (i + 1) : Word).toNat = i + 1 := num_small (by omega)
    have h2' : ((0x16 : BitVec 8).signExtend 64 : Word).toNat = 22 := by decide
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
    constructor
    · intro hne
      have : i + 1 ≠ 22 := fun e => hne (BitVec.eq_of_toNat_eq (by rw [h1, h2', e]))
      omega
    · intro hlt eq
      have := congrArg BitVec.toNat eq
      rw [h1, h2'] at this
      omega
  have s5 := cond8 o s4.dest 5 0xeb (decide (i + 1 < 22)) hCond
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have flAll : Flow r k (k+5) (TfWrite slot) :=
    ((Flow.plain s1.still).trans fl2).trans (.plain ((s3.still.trans s4.still).trans s5.still))
  have afterStill : Still r (k+2) (k+5) := (s3.still.trans s4.still).trans s5.still
  refine ⟨?_, ?_, ?_, flAll, ?_, ?_⟩
  · have hd := s5.dest
    simp only [decide_eq_true_eq] at hd
    exact Trap.rebase hd (by split <;> decide)
  · rw [s5.regs 0, s4.regs 0, nextRax]
  · intro j n0 n1
    rw [s5.regs j, s4.regs j, s3.other j n0, reg2 j, s1.other j n1]
  · have hEq : memLoad (r.state (k+5)).cpu.external (tfWord slot i) 64 =
        memLoad (r.state (k+2)).cpu.external (tfWord slot i) 64 := by
      apply memLoad_congr; intro b hb
      have ba := Pipes.small_add (a := tfWord slot i) (i := b) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [afterStill.frame _ (by omega)]
    have hSt : memLoad (r.state (k+2)).cpu.external (tfWord slot i) 64 =
        reg (stage r (k+1)) 1 := by
      have hms : memLoad (memStore (r.state (k+1)).cpu.external (tfWord slot i)
          (reg (stage r (k+1)) 1)) (tfWord slot i) 64 = reg (stage r (k+1)) 1 :=
        memLoad_memStore (n := 64) _ _ (by decide) (by decide) _
      rw [←hms]
      apply memLoad_congr; intro b hb
      have ba := Pipes.small_add (a := tfWord slot i) (i := b) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [after2 _ (by omega), hr1]
    rw [hEq, hSt, ←hr1, s1.val]
  · intro j hj hne
    have wj := tfWord_val slot hj
    apply memLoad_congr; intro b hb
    have ba := Pipes.small_add (a := tfWord slot j) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [afterStill.frame _ (by omega), after2 _ (by omega),
      memStore_getElem?_of_ne _ _ _ _ (by
        intro b2 hb2 eq
        have ba2 := Pipes.small_add (a := tfWord slot i) (i := b2) (by omega)
        rw [eq] at ba2
        omega),
      s1.still.frame _ (by omega)]

theorem procSaveTf (o : Ordinary r)
    (a : Entering r k root 0x2020b0 ret 1)
    (rdi : reg (stage r k) 7 = Roles.procAddr slot)
    (rsi : reg (stage r k) 6 = tfPtr)
    (src : TfBacked (r.state k).cpu.external tfPtr)
    (dst : ProcTfWritable (r.state k).cpu.external slot)
    (disj : (reg (stage r k) 4).toNat ≤ tfPtr.toNat) :
    let sp := reg (stage r k) 4
    let l := k + 116
    Pipes.Back r k l root ret sp ∧
    Flow r k l (TfMask sp slot) ∧
    (∀ i < 22, memLoad (r.state l).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfPtr + num (8 * i)) 64) := by
  let sp := reg (stage r k) 4
  have spHi : sp.toNat ≤ 0x1600000 := by
    have := a.stack.words.first.hi; unfold sp; omega
  have spLo : 0x1200000 ≤ sp.toNat := a.stack.words.first.lo
  have p1 : Pushed r k root 0x2020b1 (sp - 8) (reg (stage r k) 5) :=
    push o a.dest rfl a.stack.free.fst 0x55 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have st1 : Stack r (k+1) 0 [reg (stage r k) 5, ret] := a.stack.push p1
  have fl1 : Flow r k (k+1) (TfMask sp slot) :=
    (Flow.push p1 (by
      have hlo := a.stack.free.fst.lo
      have hhi := a.stack.free.fst.hi
      change 0x1200000 ≤ (sp - 8).toNat at hlo
      change (sp - 8).toNat + 8 ≤ 0x1600000 at hhi
      have hsub : (sp - 8 + 8).toNat = (sp - 8).toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.sub_add_cancel] at hsub; omega)).allow fun _ => Or.inl
  letI := binding r (k+1)
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t2, step2, e2⟩ := plain p1.dest 0x2020b4
    (mov_r64_r64_effect_step 0x2020b1 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2020b1 0x48 0xe5 (by decide) rfl)
    p1.dest.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p2 : Changed r (k+1) root 0x2020b4 5 (reg (stage r (k+1)) 4) :=
    Fetched.change step2 o e2.writes (fun j ne =>
      e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5, .rip]; simp; exact ne) rfl)
  have p3 := clearResult o (p := 0x2020b4) p2.dest (by constructor; decide; decide; kernel_rfl)
  have p4 := nop10Step o p3.dest (by constructor; decide; decide; kernel_rfl)
  have preStill : Still r (k+1) (k+4) := (p2.still.trans p3.still).trans p4.still
  have flPre : Flow r k (k+4) (TfMask sp slot) := fl1.trans (.plain preStill)
  have rdi4 : reg (stage r (k+4)) 7 = Roles.procAddr slot := by
    rw [p4.regs 7, p3.other 7 (by decide), p2.other 7 (by decide), p1.regs 7 (by decide), rdi]
  have rsi4 : reg (stage r (k+4)) 6 = tfPtr := by
    rw [p4.regs 6, p3.other 6 (by decide), p2.other 6 (by decide), p1.regs 6 (by decide), rsi]
  have rax4 : reg (stage r (k+4)) 0 = num 0 := by
    rw [p4.regs 0, p3.val, BitVec.xor_self]; rfl
  have sp4 : reg (stage r (k+4)) 4 = sp - 8 := by
    rw [p4.regs 4, p3.other 4 (by decide), p2.other 4 (by decide), p1.ptr]
  have saved4 : ∀ j, callee j → j ≠ 4 → j ≠ 5 → reg (stage r (k+4)) j = reg (stage r k) j := by
    intro j hj n4 n5
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
    rw [p4.regs j, p3.other j n0, p2.other j n5, p1.regs j n4]
  have loop : ∀ m ≤ 22,
      Reached r (k+4+5*m) root (if m < 22 then 0x2020c0 else 0x2020d5) ∧
      reg (stage r (k+4+5*m)) 0 = num m ∧
      (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k+4+5*m)) j = reg (stage r (k+4)) j) ∧
      Flow r (k+4) (k+4+5*m) (TfWrite slot) ∧
      (∀ j < m, memLoad (r.state (k+4+5*m)).cpu.external (tfWord slot j) 64 =
        memLoad (r.state k).cpu.external (tfPtr + num (8 * j)) 64) := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact ⟨by simpa using p4.dest, rax4, fun _ _ _ => rfl, .refl, fun _ lt => by omega⟩
    | succ m ih =>
      obtain ⟨hM, raxM, regM, flM, copiedM⟩ := ih (by omega)
      have flToM : Flow r k (k+4+5*m) (DispatchMask sp slot) :=
        (flPre.trans (flM.allow fun _ => Or.inr)).allow fun _ => TfMask.toDispatch
      have hHere : Reached r (k+4+5*m) root 0x2020c0 := by
        simpa [show m < 22 by omega] using hM
      obtain ⟨hNext, raxN, regN, flN, atM, otherM⟩ := saveTfStep o hHere
        ((regM 7 (by decide) (by decide)).trans rdi4)
        ((regM 6 (by decide) (by decide)).trans rsi4)
        raxM (by omega) (src.grow flToM disj) (dst.grow flToM)
      rw [show k + 4 + 5 * (m + 1) = k + 4 + 5 * m + 5 by omega]
      refine ⟨hNext, raxN, fun j n0 n1 => (regN j n0 n1).trans (regM j n0 n1), flM.trans flN, ?_⟩
      intro j hj
      by_cases eq : j = m
      · subst j
        exact atM.trans (src.wordEq flToM disj (by omega))
      · exact (otherM j (by omega) eq).trans (copiedM j (by omega))
  obtain ⟨hEnd, _, regEnd, flLoop, copiedAll⟩ := loop 22 (Nat.le_refl _)
  have hAtPop : Reached r (k+114) root 0x2020d5 := by simpa using hEnd
  have flToPop : Flow r k (k+114) (TfMask sp slot) :=
    flPre.trans (flLoop.allow fun _ => Or.inr)
  have spAtPop : reg (stage r (k+114)) 4 = sp - 8 :=
    (regEnd 4 (by decide) (by decide)).trans sp4
  have stackAtPop : Words (r.state (k+114)).cpu.external (sp - 8) [reg (stage r k) 5, ret] := by
    have w1 : Words (r.state (k+1)).cpu.external (sp - 8) [reg (stage r k) 5, ret] := by
      have := st1.words; rwa [p1.ptr] at this
    have flFrom1 : Flow r (k+1) (k+114) (ProcWrite slot) :=
      (Flow.plain preStill).trans (flLoop.allow fun _ => TfWrite.toProc)
    have keepCell : ∀ (a w : Word), Contains (r.state (k+1)).cpu.external a w →
        Contains (r.state (k+114)).cpu.external a w := by
      intro a w ca
      have alo := ca.lo; have ahi := ca.hi
      refine ⟨⟨alo, ahi, fun j hj => ?_⟩, ?_⟩
      · have ba := Pipes.small_add (a := a) (i := j) (by omega)
        rw [flFrom1.frame _ (.inl (by omega)) (fun hp => hp.offStack (by omega))]
        exact ca.live j hj
      · refine (memLoad_congr fun j hj => ?_).trans ca.value
        have ba := Pipes.small_add (a := a) (i := j) (by omega)
        simp only [memByte, PhysicalMemory.read]
        rw [flFrom1.frame _ (.inl (by omega)) (fun hp => hp.offStack (by omega))]
    exact ⟨keepCell _ _ w1.1, keepCell _ _ w1.2.1, True.intro⟩
  have q1 : Popped r (k+114) root 0x2020d6 (sp - 8) 5 (reg (stage r k) 5) :=
    pop o hAtPop spAtPop stackAtPop.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have hSpCancel : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  have wRet : Contains (r.state (k+115)).cpu.external sp ret := by
    have := (stackAtPop.shift q1.below).first
    rwa [hSpCancel] at this
  have q2 := leave o q1.dest (q1.ptr.trans hSpCancel) wRet a.low
    (by constructor; decide; decide; kernel_rfl)
  have tailStill : Still r (k+114) (k+116) := q1.still.trans q2.still
  have flTotal : Flow r k (k+116) (TfMask sp slot) := flToPop.trans (.plain tailStill)
  refine ⟨⟨q2.dest, q2.val, ?_, ?_⟩, flTotal, ?_⟩
  · intro j hj n4
    have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
    have n1 : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hj
    by_cases h5 : j = 5
    · subst j
      rw [q2.other 5 (by decide), q1.val]
    · rw [q2.other j n4, q1.regs j h5 n4, regEnd j n0 n1, saved4 j hj n4 h5]
  · intro x xlo xhi
    change (sp + 8).toNat ≤ x.toNat at xlo
    have hsp8 : (sp + 8).toNat = sp.toNat + 8 := by
      rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    refine flTotal.frame x (.inl xhi) ?_
    rintro (hs | hp)
    · have := hs.2; omega
    · exact hp.toProc.offStack (by omega)
  · intro i hi
    have wb := tfWord_val slot hi
    have fb := tfBase_val slot
    have sl := slot.isLt
    have same : memLoad (r.state (k+116)).cpu.external (tfWord slot i) 64 =
        memLoad (r.state (k+114)).cpu.external (tfWord slot i) 64 := by
      apply memLoad_congr; intro j hj
      have ba := Pipes.small_add (a := tfWord slot i) (i := j) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [tailStill.frame _ (by omega)]
    exact same.trans (copiedAll i hi)

end Dispatch
end JobChannel.HTTPS.Agent.Low
