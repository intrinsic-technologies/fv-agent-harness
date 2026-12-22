import Harness.Proofs.SpecSupport.Platform.StackFloor
import Harness.Proofs.TrapOps
import Harness.Proofs.PipeStackReservation

noncomputable section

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
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Trap
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret w : Word}

def entryTf (r : KernelRun) (k : Nat) : List Word :=
  [ reg (stage r k) 15, reg (stage r k) 14, reg (stage r k) 13, reg (stage r k) 12,
    reg (stage r k) 11, reg (stage r k) 10, reg (stage r k) 9,  reg (stage r k) 8,
    reg (stage r k) 5,  reg (stage r k) 7,  reg (stage r k) 6,  reg (stage r k) 2,
    reg (stage r k) 1,  reg (stage r k) 3,  reg (stage r k) 0,  0x100,
    0,                  reg (stage r k) 1,  0x2b,               reg (stage r k) 11,
    reg (stage r k) 4,  0x23 ]

def StackBacked (m : Ram) : Prop :=
  ∀ x : Word, stackFloor ≤ x.toNat → x.toNat < 0x1240000 → (m[x]?).isSome

theorem StackBacked.cell (h : StackBacked mem) (lo : stackFloor ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Cell mem a := by
  refine ⟨Nat.le_trans stackFloor_min lo, by omega, fun j hj => ?_⟩
  have ba := Pipes.small_add (a := a) (i := j) (by omega)
  exact h _ (by omega) (by omega)

theorem StackBacked.space (h : StackBacked mem) {d : Nat} (a : Word)
    (lo : stackFloor + 8 * d ≤ a.toNat) (hi : a.toNat ≤ 0x1240000) :
    Space mem a d := by
  induction d generalizing a with
  | zero => exact True.intro
  | succ d ih =>
    have sub8 : (a - 8).toNat = a.toNat - 8 := by
      rw [BitVec.toNat_sub_of_le (by change 8 ≤ a.toNat; omega)]; rfl
    exact ⟨h.cell (by omega) (by omega), ih (a - 8) (by omega) (by omega)⟩

theorem StackBacked.flow {P : Word → Prop} (h : StackBacked (r.state k).cpu.external)
    (fl : Flow r k l P) : StackBacked (r.state l).cpu.external :=
  fun x hlo hhi => fl.live x (.inl (by omega)) (h x hlo hhi)

private theorem pushFlow (p : Pushed r k root q a w) (hi : a.toNat + 8 ≤ kstackTop.toNat) :
    Flow r k (k+1) TrapEntryMask :=
  (Flow.push p hi).allow fun _ => Or.inl

private theorem pushWords {a b w : Word} {vs : List Word}
    (p : Pushed r k root q a w) (eq : a + 8 = b) (prior : Words (r.state k).cpu.external b vs) :
    Words (r.state (k+1)).cpu.external a (w :: vs) := by
  have cell' : Cell (r.state (k+1)).cpu.external a :=
    ⟨p.entry.lo, p.entry.hi, fun j hj => by
      have hi := p.entry.hi
      have ba := Pipes.small_add (a := a) (i := j) (by omega)
      rw [p.store _ (by omega)]
      exact memStore_isSome _ _ _ _ (p.entry.live j hj)⟩
  refine ⟨⟨cell', p.top⟩, ?_⟩
  rw [eq]
  exact prior.above fun y ylo yhi => by
    rw [p.store y yhi]
    refine memStore_getElem?_of_ne _ _ _ _ fun j hj hit => ?_
    have hi := p.entry.hi
    have ba := Pipes.small_add (a := a) (i := j) (by omega)
    have eb : (a + 8).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add]; change (a.toNat + 8) % 2^64 = a.toNat + 8; omega
    rw [eq] at eb
    rw [hit] at ba
    omega

theorem wordsGet {vs : List Word} {b : Word} (h : Words mem b vs)
    (hi : b.toNat + 8 * vs.length ≤ 0x1600000) {j : Nat} (hj : j < vs.length) :
    Contains mem (b + num (8 * j)) vs[j] := by
  induction vs generalizing b j with
  | nil => cases hj
  | cons v rest ih =>
    rw [List.length_cons] at hi hj
    cases j with
    | zero =>
      have eq0 : b + num (8 * 0) = b := by unfold num; exact BitVec.add_zero b
      rw [eq0]; exact h.first
    | succ j =>
      have step := stepUp h.first.toCell
      have eqS : b + num (8 * (j + 1)) = (b + 8) + num (8 * j) := by
        unfold num; rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eqS]
      exact ih h.rest (by omega) (by omega)

theorem syscallEntry (o : Ordinary r) (h : Reached r k root 0x207070)
    (rspWr : Writable (r.state k).cpu.external userRspAddr 8)
    (stk : StackBacked (r.state k).cpu.external) :
    Entering r (k+27) root 0x200c70 0x2070b2 23 ∧
    Flow r k (k+27) TrapEntryMask ∧
    reg (stage r (k+27)) 7 = kstackTf ∧
    reg (stage r (k+27)) 4 = 0x123ff48 ∧
    Words (r.state (k+27)).cpu.external kstackTf (entryTf r k) ∧
    StackBacked (r.state (k+27)).cpu.external := by
  have uAddr : userRspAddr.toNat = 0x62a980 := rfl
  obtain ⟨h1, aft0, _, _, regs0, fl0raw⟩ := store64Step o h 0x48 (by decide) (.rip 0x00423909)
    (by decide) (by decide) (by decide) 4
    (by constructor; decide; decide; kernel_rfl)
    (by change (0x207070 : Word) + BitVec.ofNat 64 7 + (0x00423909 : BitVec 32).signExtend 64 = userRspAddr; decide)
    rspWr (by unfold userRspAddr; decide)
  have h1' : Reached r (k+1) root 0x207077 := rebase h1 (by decide)
  have fl0 : Flow r k (k+1) TrapEntryMask :=
    fl0raw.allow fun _ hy => .inr hy
  have stk1 : StackBacked (r.state (k+1)).cpu.external := stk.flow fl0
  have userRspVal1 : memLoad (r.state (k+1)).cpu.external userRspAddr 64 = reg (stage r k) 4 := by
    have hr4 : gprNumber 0 (rexR (UInt8.toBitVec 0x48)) 4 = 4 := by decide
    have eqLoad : memLoad (r.state (k+1)).cpu.external userRspAddr 64 =
        memLoad (memStore (r.state k).cpu.external userRspAddr (reg (stage r k) 4)) userRspAddr 64 := by
      apply memLoad_congr; intro j hj
      have ba := Pipes.small_add (a := userRspAddr) (i := j) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [aft0 _ (by omega), hr4]
    exact eqLoad.trans (memLoad_memStore _ _ (by decide) (by decide) _)
  have userRspRd1 : Backed (r.state (k+1)).cpu.external userRspAddr 8 := by
    refine ⟨rspWr.toBacked.lo, rspWr.toBacked.hi, fun j hj => ?_⟩
    have ba := Pipes.small_add (a := userRspAddr) (i := j) (by omega)
    exact fl0.live _ (.inl (by omega)) (rspWr.toBacked.live j hj)
  have p1 := mov64Imm32Step o h1' 0x48 0xc4 (by decide) (by decide) (by decide) 0x01240000
    (by constructor; decide; decide; kernel_rfl)
  have h2 : Reached r (k+2) root 0x20707e := rebase p1.dest (by decide)
  have fl1 : Flow r (k+1) (k+2) TrapEntryMask := .plain p1.still
  have stk2 : StackBacked (r.state (k+2)).cpu.external := stk1.flow fl1
  have hr4_1 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xc4) = 4 := by decide
  have rsp2 : reg (stage r (k+2)) 4 = 0x1240000 := by
    have := hr4_1 ▸ p1.val; exact this.trans (by decide)
  have r2 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+2)) j = reg (stage r k) j :=
    (p1.other j (by rw [hr4_1]; exact ne4)).trans (regs0 j)
  have p2 := pushImm8Step (a := 0x123fff8) o h2 (by rw [rsp2]; decide) (stk2.cell (by decide) (by decide)) 0x23
    (by constructor; decide; decide; kernel_rfl)
  have h3 : Reached r (k+3) root 0x207080 := rebase p2.dest (by decide)
  have fl2 : Flow r (k+2) (k+3) TrapEntryMask := pushFlow p2 (by unfold kstackTop; decide)
  have stk3 := stk2.flow fl2
  have w2 : Words (r.state (k+3)).cpu.external 0x123fff8 [0x23] := by
    have := pushWords p2 (b := 0x1240000) (vs := []) (by decide) True.intro
    exact (by decide : (0x23 : BitVec 8).signExtend 64 = 0x23) ▸ this
  have userRspRd3 : Backed (r.state (k+3)).cpu.external userRspAddr 8 := by
    have fl12 := fl1.trans fl2
    refine ⟨userRspRd1.lo, userRspRd1.hi, fun j hj => ?_⟩
    have ba := Pipes.small_add (a := userRspAddr) (i := j) (by omega)
    exact fl12.live _ (.inl (by omega)) (userRspRd1.live j hj)
  have userRspVal3 : memLoad (r.state (k+3)).cpu.external userRspAddr 64 = reg (stage r k) 4 := by
    refine (memLoad_congr fun j hj => ?_).trans userRspVal1
    have ba := Pipes.small_add (a := userRspAddr) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [p2.store _ (by omega), memStore_getElem?_of_ne _ _ _ _ (fun i hi eq => by
      have hff8 : (0x123fff8 : Word).toNat = 0x123fff8 := rfl
      have bi := Pipes.small_add (a := (0x123fff8 : Word)) (i := i) (by omega)
      rw [eq] at bi; omega), p1.below _ (by omega)]
  have p3 := pushMem64Step (a := 0x123fff0) o h3 (.rip 0x004238fa) (by decide) (by decide) (by decide)
    (by rw [p2.ptr]; decide) (stk3.cell (by decide) (by decide))
    (by constructor; decide; decide; kernel_rfl)
    (by change (0x207080 : Word) + BitVec.ofNat 64 6 + (0x004238fa : BitVec 32).signExtend 64 = userRspAddr; decide)
    userRspRd3
  have h4 : Reached r (k+4) root 0x207086 := rebase p3.dest (by decide)
  have fl3 := pushFlow p3 (by unfold kstackTop; decide)
  have stk4 := stk3.flow fl3
  have w3 : Words (r.state (k+4)).cpu.external 0x123fff0 [reg (stage r k) 4, 0x23] := by
    have := pushWords p3 (by decide) w2
    rwa [userRspVal3] at this
  have r4 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+4)) j = reg (stage r k) j :=
    (p3.regs j ne4).trans ((p2.regs j ne4).trans (r2 j ne4))
  have p4 := pushHi (a := 0x123ffe8) o h4 (by rw [p3.ptr]; decide) (stk4.cell (by decide) (by decide)) 0x53 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have h5 : Reached r (k+5) root 0x207088 := rebase p4.dest (by decide)
  have fl4 := pushFlow p4 (by unfold kstackTop; decide)
  have stk5 := stk4.flow fl4
  have w4 : Words (r.state (k+5)).cpu.external 0x123ffe8 [reg (stage r k) 11, reg (stage r k) 4, 0x23] := by
    have := pushWords p4 (by decide) w3
    have hr : gprNumber 0 1 (opcodeReg 0x53) = 11 := by decide
    rw [hr, r4 11 (by decide)] at this; exact this
  have p5 := pushImm8Step (a := 0x123ffe0) o h5 (by rw [p4.ptr]; decide) (stk5.cell (by decide) (by decide)) 0x2b
    (by constructor; decide; decide; kernel_rfl)
  have h6 : Reached r (k+6) root 0x20708a := rebase p5.dest (by decide)
  have fl5 := pushFlow p5 (by unfold kstackTop; decide)
  have stk6 := stk5.flow fl5
  have w5 : Words (r.state (k+6)).cpu.external 0x123ffe0 [0x2b, reg (stage r k) 11, reg (stage r k) 4, 0x23] := by
    have := pushWords p5 (by decide) w4
    exact (by decide : (0x2b : BitVec 8).signExtend 64 = 0x2b) ▸ this
  have p6 := push (a := 0x123ffd8) o h6 (by rw [p5.ptr]; decide) (stk6.cell (by decide) (by decide)) 0x51 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have h7 : Reached r (k+7) root 0x20708b := rebase p6.dest (by decide)
  have fl6 := pushFlow p6 (by unfold kstackTop; decide)
  have stk7 := stk6.flow fl6
  have r6 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+6)) j = reg (stage r k) j :=
    (p5.regs j ne4).trans ((p4.regs j ne4).trans (r4 j ne4))
  have w6 : Words (r.state (k+7)).cpu.external 0x123ffd8
      [reg (stage r k) 1, 0x2b, reg (stage r k) 11, reg (stage r k) 4, 0x23] := by
    have := pushWords p6 (by decide) w5
    have hr : gprNumber 0 0 (opcodeReg 0x51) = 1 := by decide
    rw [hr, r6 1 (by decide)] at this; exact this
  have p7 := pushImm8Step (a := 0x123ffd0) o h7 (by rw [p6.ptr]; decide) (stk7.cell (by decide) (by decide)) 0x0
    (by constructor; decide; decide; kernel_rfl)
  have h8 : Reached r (k+8) root 0x20708d := rebase p7.dest (by decide)
  have fl7 := pushFlow p7 (by unfold kstackTop; decide)
  have stk8 := stk7.flow fl7
  have w7 : Words (r.state (k+8)).cpu.external 0x123ffd0
      [0, reg (stage r k) 1, 0x2b, reg (stage r k) 11, reg (stage r k) 4, 0x23] := by
    have := pushWords p7 (by decide) w6
    exact (by decide : (0 : BitVec 8).signExtend 64 = 0) ▸ this
  have p8 := pushImm32Step (a := 0x123ffc8) o h8 (by rw [p7.ptr]; decide) (stk8.cell (by decide) (by decide)) 0x100
    (by constructor; decide; decide; kernel_rfl)
  have h9 : Reached r (k+9) root 0x207092 := rebase p8.dest (by decide)
  have fl8 := pushFlow p8 (by unfold kstackTop; decide)
  have stk9 := stk8.flow fl8
  have w8 : Words (r.state (k+9)).cpu.external 0x123ffc8
      [0x100, 0, reg (stage r k) 1, 0x2b, reg (stage r k) 11, reg (stage r k) 4, 0x23] := by
    have := pushWords p8 (by decide) w7
    exact (by decide : (0x100 : BitVec 32).signExtend 64 = 0x100) ▸ this
  have r9 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+9)) j = reg (stage r k) j :=
    (p8.regs j ne4).trans ((p7.regs j ne4).trans ((p6.regs j ne4).trans (r6 j ne4)))
  have p9 := push (a := 0x123ffc0) o h9 (by rw [p8.ptr]; decide) (stk9.cell (by decide) (by decide)) 0x50 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl9 := pushFlow p9 (by unfold kstackTop; decide); have stk10 := stk9.flow fl9
  have w9 := (by have hr : gprNumber 0 0 (opcodeReg 0x50) = 0 := by decide
                 have := pushWords p9 (by decide) w8
                 rw [hr, r9 0 (by decide)] at this; exact this :
    Words (r.state (k+10)).cpu.external 0x123ffc0 (reg (stage r k) 0 :: _))
  have p10 := push (a := 0x123ffb8) o (rebase (q := 0x207093) p9.dest (by decide)) (by rw [p9.ptr]; decide) (stk10.cell (by decide) (by decide)) 0x53 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl10 := pushFlow p10 (by unfold kstackTop; decide); have stk11 := stk10.flow fl10
  have w10 := (by have hr : gprNumber 0 0 (opcodeReg 0x53) = 3 := by decide
                  have := pushWords p10 (by decide) w9
                  rw [hr, p9.regs 3 (by decide), r9 3 (by decide)] at this; exact this :
    Words (r.state (k+11)).cpu.external 0x123ffb8 (reg (stage r k) 3 :: _))
  have p11 := push (a := 0x123ffb0) o (rebase (q := 0x207094) p10.dest (by decide)) (by rw [p10.ptr]; decide) (stk11.cell (by decide) (by decide)) 0x51 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl11 := pushFlow p11 (by unfold kstackTop; decide); have stk12 := stk11.flow fl11
  have w11 := (by have hr : gprNumber 0 0 (opcodeReg 0x51) = 1 := by decide
                  have := pushWords p11 (by decide) w10
                  rw [hr, p10.regs 1 (by decide), p9.regs 1 (by decide), r9 1 (by decide)] at this; exact this :
    Words (r.state (k+12)).cpu.external 0x123ffb0 (reg (stage r k) 1 :: _))
  have p12 := push (a := 0x123ffa8) o (rebase (q := 0x207095) p11.dest (by decide)) (by rw [p11.ptr]; decide) (stk12.cell (by decide) (by decide)) 0x52 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl12 := pushFlow p12 (by unfold kstackTop; decide); have stk13 := stk12.flow fl12
  have r12 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+12)) j = reg (stage r k) j :=
    (p11.regs j ne4).trans ((p10.regs j ne4).trans ((p9.regs j ne4).trans (r9 j ne4)))
  have w12 := (by have hr : gprNumber 0 0 (opcodeReg 0x52) = 2 := by decide
                  have := pushWords p12 (by decide) w11
                  rw [hr, r12 2 (by decide)] at this; exact this :
    Words (r.state (k+13)).cpu.external 0x123ffa8 (reg (stage r k) 2 :: _))
  have p13 := push (a := 0x123ffa0) o (rebase (q := 0x207096) p12.dest (by decide)) (by rw [p12.ptr]; decide) (stk13.cell (by decide) (by decide)) 0x56 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl13 := pushFlow p13 (by unfold kstackTop; decide); have stk14 := stk13.flow fl13
  have w13 := (by have hr : gprNumber 0 0 (opcodeReg 0x56) = 6 := by decide
                  have := pushWords p13 (by decide) w12
                  rw [hr, p12.regs 6 (by decide), r12 6 (by decide)] at this; exact this :
    Words (r.state (k+14)).cpu.external 0x123ffa0 (reg (stage r k) 6 :: _))
  have p14 := push (a := 0x123ff98) o (rebase (q := 0x207097) p13.dest (by decide)) (by rw [p13.ptr]; decide) (stk14.cell (by decide) (by decide)) 0x57 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl14 := pushFlow p14 (by unfold kstackTop; decide); have stk15 := stk14.flow fl14
  have w14 := (by have hr : gprNumber 0 0 (opcodeReg 0x57) = 7 := by decide
                  have := pushWords p14 (by decide) w13
                  rw [hr, p13.regs 7 (by decide), p12.regs 7 (by decide), r12 7 (by decide)] at this; exact this :
    Words (r.state (k+15)).cpu.external 0x123ff98 (reg (stage r k) 7 :: _))
  have p15 := push (a := 0x123ff90) o (rebase (q := 0x207098) p14.dest (by decide)) (by rw [p14.ptr]; decide) (stk15.cell (by decide) (by decide)) 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl15 := pushFlow p15 (by unfold kstackTop; decide); have stk16 := stk15.flow fl15
  have r15 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+15)) j = reg (stage r k) j :=
    (p14.regs j ne4).trans ((p13.regs j ne4).trans ((p12.regs j ne4).trans (r12 j ne4)))
  have w15 := (by have hr : gprNumber 0 0 (opcodeReg 0x55) = 5 := by decide
                  have := pushWords p15 (by decide) w14
                  rw [hr, r15 5 (by decide)] at this; exact this :
    Words (r.state (k+16)).cpu.external 0x123ff90 (reg (stage r k) 5 :: _))
  have p16 := pushHi (a := 0x123ff88) o (rebase (q := 0x207099) p15.dest (by decide)) (by rw [p15.ptr]; decide) (stk16.cell (by decide) (by decide)) 0x50 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl16 := pushFlow p16 (by unfold kstackTop; decide); have stk17 := stk16.flow fl16
  have w16 := (by have hr : gprNumber 0 1 (opcodeReg 0x50) = 8 := by decide
                  have := pushWords p16 (by decide) w15
                  rw [hr, p15.regs 8 (by decide), r15 8 (by decide)] at this; exact this :
    Words (r.state (k+17)).cpu.external 0x123ff88 (reg (stage r k) 8 :: _))
  have p17 := pushHi (a := 0x123ff80) o (rebase (q := 0x20709b) p16.dest (by decide)) (by rw [p16.ptr]; decide) (stk17.cell (by decide) (by decide)) 0x51 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl17 := pushFlow p17 (by unfold kstackTop; decide); have stk18 := stk17.flow fl17
  have w17 := (by have hr : gprNumber 0 1 (opcodeReg 0x51) = 9 := by decide
                  have := pushWords p17 (by decide) w16
                  rw [hr, p16.regs 9 (by decide), p15.regs 9 (by decide), r15 9 (by decide)] at this; exact this :
    Words (r.state (k+18)).cpu.external 0x123ff80 (reg (stage r k) 9 :: _))
  have p18 := pushHi (a := 0x123ff78) o (rebase (q := 0x20709d) p17.dest (by decide)) (by rw [p17.ptr]; decide) (stk18.cell (by decide) (by decide)) 0x52 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl18 := pushFlow p18 (by unfold kstackTop; decide); have stk19 := stk18.flow fl18
  have r18 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+18)) j = reg (stage r k) j :=
    (p17.regs j ne4).trans ((p16.regs j ne4).trans ((p15.regs j ne4).trans (r15 j ne4)))
  have w18 := (by have hr : gprNumber 0 1 (opcodeReg 0x52) = 10 := by decide
                  have := pushWords p18 (by decide) w17
                  rw [hr, r18 10 (by decide)] at this; exact this :
    Words (r.state (k+19)).cpu.external 0x123ff78 (reg (stage r k) 10 :: _))
  have p19 := pushHi (a := 0x123ff70) o (rebase (q := 0x20709f) p18.dest (by decide)) (by rw [p18.ptr]; decide) (stk19.cell (by decide) (by decide)) 0x53 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl19 := pushFlow p19 (by unfold kstackTop; decide); have stk20 := stk19.flow fl19
  have w19 := (by have hr : gprNumber 0 1 (opcodeReg 0x53) = 11 := by decide
                  have := pushWords p19 (by decide) w18
                  rw [hr, p18.regs 11 (by decide), r18 11 (by decide)] at this; exact this :
    Words (r.state (k+20)).cpu.external 0x123ff70 (reg (stage r k) 11 :: _))
  have p20 := pushHi (a := 0x123ff68) o (rebase (q := 0x2070a1) p19.dest (by decide)) (by rw [p19.ptr]; decide) (stk20.cell (by decide) (by decide)) 0x54 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl20 := pushFlow p20 (by unfold kstackTop; decide); have stk21 := stk20.flow fl20
  have w20 := (by have hr : gprNumber 0 1 (opcodeReg 0x54) = 12 := by decide
                  have := pushWords p20 (by decide) w19
                  rw [hr, p19.regs 12 (by decide), p18.regs 12 (by decide), r18 12 (by decide)] at this; exact this :
    Words (r.state (k+21)).cpu.external 0x123ff68 (reg (stage r k) 12 :: _))
  have p21 := pushHi (a := 0x123ff60) o (rebase (q := 0x2070a3) p20.dest (by decide)) (by rw [p20.ptr]; decide) (stk21.cell (by decide) (by decide)) 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl21 := pushFlow p21 (by unfold kstackTop; decide); have stk22 := stk21.flow fl21
  have r21 (j : BitVec 5) (ne4 : j ≠ 4) : reg (stage r (k+21)) j = reg (stage r k) j :=
    (p20.regs j ne4).trans ((p19.regs j ne4).trans ((p18.regs j ne4).trans (r18 j ne4)))
  have w21 := (by have hr : gprNumber 0 1 (opcodeReg 0x55) = 13 := by decide
                  have := pushWords p21 (by decide) w20
                  rw [hr, r21 13 (by decide)] at this; exact this :
    Words (r.state (k+22)).cpu.external 0x123ff60 (reg (stage r k) 13 :: _))
  have p22 := pushHi (a := 0x123ff58) o (rebase (q := 0x2070a5) p21.dest (by decide)) (by rw [p21.ptr]; decide) (stk22.cell (by decide) (by decide)) 0x56 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl22 := pushFlow p22 (by unfold kstackTop; decide); have stk23 := stk22.flow fl22
  have w22 := (by have hr : gprNumber 0 1 (opcodeReg 0x56) = 14 := by decide
                  have := pushWords p22 (by decide) w21
                  rw [hr, p21.regs 14 (by decide), r21 14 (by decide)] at this; exact this :
    Words (r.state (k+23)).cpu.external 0x123ff58 (reg (stage r k) 14 :: _))
  have p23 := pushHi (a := 0x123ff50) o (rebase (q := 0x2070a7) p22.dest (by decide)) (by rw [p22.ptr]; decide) (stk23.cell (by decide) (by decide)) 0x57 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have fl23 := pushFlow p23 (by unfold kstackTop; decide); have stk24 := stk23.flow fl23
  have w23 : Words (r.state (k+24)).cpu.external kstackTf (entryTf r k) := by
    have hr : gprNumber 0 1 (opcodeReg 0x57) = 15 := by decide
    have := pushWords p23 (by decide) w22
    rw [hr, p22.regs 15 (by decide), p21.regs 15 (by decide), r21 15 (by decide)] at this
    exact this
  have p24 := cldStep o (rebase (q := 0x2070a9) p23.dest (by decide)) (by constructor; decide; decide; kernel_rfl)
  have fl24 : Flow r (k+24) (k+25) TrapEntryMask := .plain p24.still
  have stk25 := stk24.flow fl24
  letI := binding r (k+25)
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have h25 : Reached r (k+25) root 0x2070aa := rebase p24.dest (by decide)
  obtain ⟨_, step25, e25⟩ := plain h25 0x2070ad
    (mov_r64_r64_effect_step 0x2070aa 0x48 0xe7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2070aa 0x48 0xe7 (by decide) rfl)
    h25.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p25 : Changed r (k+25) root 0x2070ad 7 (reg (stage r (k+25)) 4) :=
    Fetched.change step25 o e25.writes (fun j ne =>
      e25.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7, .rip]; simp; exact ne) rfl)
  have fl25 : Flow r (k+25) (k+26) TrapEntryMask := .plain p25.still
  have stk26 := stk25.flow fl25
  have rsp25 : reg (stage r (k+25)) 4 = kstackTf := (p24.regs 4).trans p23.ptr
  have rsp26 : reg (stage r (k+26)) 4 = kstackTf := (p25.other 4 (by decide)).trans rsp25
  have rdi26 : reg (stage r (k+26)) 7 = kstackTf := p25.val.trans rsp25
  have p26Raw := call (a := 0x123ff48) o p25.dest (by rw [rsp26]; unfold kstackTf; decide)
    (stk26.cell (by decide) (by decide)) 0xffff9bbe (by constructor; decide; decide; kernel_rfl) (by decide)
  have p26 : Pushed r (k+26) root 0x200c70 0x123ff48 0x2070b2 :=
    (by decide : branchTarget 0x2070ad 5 ((0xffff9bbe : BitVec 32).signExtend 64) = 0x200c70) ▸
      ((by decide : (0x2070ad : Word) + 5 = 0x2070b2) ▸ p26Raw)
  have fl26 := pushFlow p26 (by unfold kstackTop; decide)
  have stk27 := stk26.flow fl26
  have flAll : Flow r k (k+27) TrapEntryMask :=
    ((((((fl0.trans fl1).trans (fl2.trans fl3)).trans ((fl4.trans fl5).trans (fl6.trans fl7))).trans
      (((fl8.trans fl9).trans (fl10.trans fl11)).trans ((fl12.trans fl13).trans (fl14.trans fl15)))).trans
      (((fl16.trans fl17).trans (fl18.trans fl19)).trans ((fl20.trans fl21).trans (fl22.trans fl23)))).trans
      ((fl24.trans fl25).trans fl26))
  have w27 : Words (r.state (k+27)).cpu.external kstackTf (entryTf r k) := by
    have w26 := w23.above (fun y _ yhi => (p24.still.trans p25.still).frame y yhi)
    exact w26.above (fun y ylo yhi => by
      rw [p26.store y yhi]
      exact memStore_getElem?_of_ne _ _ _ _ fun j hj eq => by
        have h48 : (0x123ff48 : Word).toNat = 0x123ff48 := rfl
        have ba := Pipes.small_add (a := (0x123ff48 : Word)) (i := j) (by omega)
        rw [eq] at ba; change 0x123ff50 ≤ y.toNat at ylo; omega)
  have top27 : Words (r.state (k+27)).cpu.external (reg (stage r (k+27)) 4) [0x2070b2] := by
    rw [p26.ptr]
    exact ⟨⟨stk27.cell (by decide) (by decide), p26.top⟩, True.intro⟩
  have sp27 : Space (r.state (k+27)).cpu.external (reg (stage r (k+27)) 4) 23 := by
    exact p26.ptr.symm ▸ stk27.space (d := 23) 0x123ff48 (by decide) (by decide)
  exact ⟨⟨p26.dest, ⟨sp27, top27⟩, by decide⟩, flAll,
    (p26.regs 7 (by decide)).trans rdi26, p26.ptr, w27, stk27⟩

theorem syscallReturnJmp (o : Ordinary r) (h : Reached r k root 0x2070b2) :
    Retained r k root 0x2070b7 := by
  have j := jump32 o h 0 (by constructor; decide; decide; kernel_rfl) (by decide)
  exact (by decide : branchTarget 0x2070b2 5 ((0 : BitVec 32).signExtend 64) = 0x2070b7) ▸ j

end Trap
end JobChannel.HTTPS.Agent.Low
