import Harness.Proofs.ProcReset
import Harness.Proofs.ForkExecBytes
import Harness.Proofs.FdConfinement
import X86Proofs.Instructions.NopMem.Triple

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

open ForkBytes Channel
variable {srcSlot : Fin 16}

private theorem sourceUnchanged (ne : slot ≠ srcSlot)
    (fl : Flow r k l (TfWrite slot)) (hi : i < 22) :
    memLoad (r.state l).cpu.external (tfWord srcSlot i) 64 =
      memLoad (r.state k).cpu.external (tfWord srcSlot i) 64 := by
  have a := tfBase_val slot
  have b := tfBase_val srcSlot
  have w := tfWord_val srcSlot hi
  have d : slot.val ≠ srcSlot.val := fun e => ne (Fin.ext e)
  apply flowMemLoadEq fl _ _ (by omega)
  intro j hj bad
  have := Pipes.small_add (a := tfWord srcSlot i) (i := j) (by omega)
  unfold TfWrite at bad
  omega

private theorem alignTF (o : Ordinary r) (h : Reached r k root 0x2014b5) :
    Retained r k root 0x2014c0 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2014c0
    (nop_m_effect_step 0x2014b5 [0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x2014b5 [0x66,0x66,0x2e] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc b2014b5 rfl rfl
  exact Fetched.keep step o fun j => e.agrees.agree (.reg j) (by simp) rfl

private theorem tfScaled (hi : i < 22) :
    (num (64+i) : Word) <<< 3 = num 512 + num (8 * i) := by
  rw [num_add]
  apply BitVec.eq_of_toNat_eq
  simp only [num, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem tfCopyStep (o : Ordinary r) (h : Reached r k root 0x2014c0)
    (child : reg (stage r k) 12 = num (slot.val * 912))
    (parent : reg (stage r k) 3 = Roles.procAddr srcSlot)
    (rax : reg (stage r k) 0 = num (64+i))
    (hi : i < 22)
    (live : LiveTables (r.state k).cpu.external) :
    Reached r (k+5) root (if i + 1 < 22 then 0x2014c0 else 0x2014d5) ∧
    reg (stage r (k+5)) 0 = num (64+i+1) ∧
    (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k+5)) j = reg (stage r k) j) ∧
    Flow r k (k+5) (TfWrite slot) ∧
    memLoad (r.state (k+5)).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfWord srcSlot i) 64 ∧
    (∀ j < 22, j ≠ i →
      memLoad (r.state (k+5)).cpu.external (tfWord slot j) 64 =
      memLoad (r.state k).cpu.external (tfWord slot j) 64) := by
  have sb := tfBase_val srcSlot
  have sw := tfWord_val srcSlot hi
  have s1 := load64Step o h 0x48 (by decide) 1 (.sib 3 (some 0) 3 .none) (by decide) rfl rfl
    b2014c0
    (by change reg (stage r k) 3 + (reg (stage r k) 0 <<< 3) + 0#64 = _
        rw [parent,rax,tfScaled hi,BitVec.add_zero,← BitVec.add_assoc]; rfl)
    (live.backed (a := tfWord srcSlot i) (by omega) (by omega))
  have fb := tfBase_val slot
  have wb := tfWord_val slot hi
  have wr1 : Writable (r.state (k+1)).cpu.external (tfWord slot i) 8 :=
    (live.flow (P := fun _ => False) (.plain s1.still)).writable (by omega) (by omega)
  obtain ⟨h2, reg2, fl2, after2⟩ := store64Step (P := TfWrite slot) o s1.dest 0x49 (by decide) 1
    (.sib 12 (some 0) 3 (.d32 0x20d210)) (by decide) rfl rfl b2014c4
    (by change reg (stage r (k+1)) 12 + (reg (stage r (k+1)) 0 <<< 3) + 0x20d210 = _
        rw [s1.other 12 (by decide),s1.other 0 (by decide),child,rax,tfScaled hi,
          BitVec.add_assoc (num (slot.val * 912)) (num 512 + num (8 * i)),
          BitVec.add_comm (num 512 + num (8 * i)),← BitVec.add_assoc,← BitVec.add_assoc]
        have base := (by decide : ∀ s : Fin 16, num (s.val * 912) + 0x20d210 = Roles.procAddr s) slot
        rw [base]; rfl)
    wr1 (by omega)
    (fun j hj => by
      have ba := Pipes.small_add (a := tfWord slot i) (i := j) (by omega)
      exact ⟨by omega, by omega⟩)
  have s3 : Changed r (k+2) root 0x2014cf 0 (reg (stage r (k+2)) 0 + 1) :=
    inc64Step o h2 0x48 0xc0 (by decide) rfl rfl b2014cc
  obtain ⟨s4, fl4⟩ := cmp64Imm8Step o s3.dest 0x48 0xf8 0x56 (by decide) (by decide) (by decide)
    b2014cf
  have hr0 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xf8) = 0 := by decide
  have nextRax : reg (stage r (k+3)) 0 = num (64+i+1) := by
    rw [s3.val, reg2 0, s1.other 0 (by decide), rax, num_inc]
  have hCond : cc (stage r (k+4)) 5 = decide (i + 1 < 22) := by
    rw [cc, fl4, hr0, condHolds_5, cmpSpec_ZF, nextRax]
    have h1 : (num (64+i+1) : Word).toNat = 64+i+1 := num_small (by omega)
    have h2' : ((0x56 : BitVec 8).signExtend 64 : Word).toNat = 86 := by decide
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
    constructor
    · intro hne
      have : 64+i+1 ≠ 86 := fun e => hne (BitVec.eq_of_toNat_eq (by rw [h1, h2', e]))
      omega
    · intro hlt eq
      have := congrArg BitVec.toNat eq
      rw [h1, h2'] at this
      omega
  have s5 := cond8 o s4.dest 5 0xeb (decide (i + 1 < 22)) hCond
    b2014d3 (by decide)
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
  · rw [stillMemLoadEq afterStill _ 64 (by omega),
      memLoad_after_store_self after2 (by omega) (by decide) (by decide)]
    exact s1.val
  · intro j hj hne
    have wj := tfWord_val slot hj
    rw [stillMemLoadEq afterStill _ 64 (by omega),
      memLoad_after_store_disjoint 64 after2 (by omega) (by omega) (by omega)]
    exact stillMemLoadEq s1.still _ 64 (by omega)

end Dispatch
namespace Channel
open Dispatch ForkBytes
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
variable {slot srcSlot : Fin 16} {ret sp : Word}

theorem tf_copy (o : Ordinary r) (h : Reached r k root 0x2014b0)
    (child : reg (stage r k) 12 = num (slot.val * 912))
    (parent : reg (stage r k) 3 = Roles.procAddr srcSlot)
    (ne : slot ≠ srcSlot) (live : LiveTables (r.state k).cpu.external) :
    Reached r (k+112) root 0x2014d5 ∧
    (∀ j, callee j → reg (stage r (k+112)) j = reg (stage r k) j) ∧
    Flow r k (k+112) (TfWrite slot) ∧
    (∀ i < 22, memLoad (r.state (k+112)).cpu.external (tfWord slot i) 64 =
      memLoad (r.state k).cpu.external (tfWord srcSlot i) 64) := by
  have p1 : Changed r k root 0x2014b5 0 (num 64) :=
    mov32Imm32Step o h 0xb8 (by unfold MovImmOpcode; decide) 64 b2014b0
  have p2 := alignTF o p1.dest
  have flPre : Flow r k (k+2) (TfWrite slot) := .plain (p1.still.trans p2.still)
  have keep (j) (ne : j ≠ 0) := (p2.regs j).trans (p1.other j ne)
  have rax2 : reg (stage r (k+2)) 0 = num 64 := (p2.regs 0).trans p1.val
  have loop : ∀ m ≤ 22,
      Reached r (k+2+5*m) root (if m < 22 then 0x2014c0 else 0x2014d5) ∧
      reg (stage r (k+2+5*m)) 0 = num (64+m) ∧
      (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k+2+5*m)) j = reg (stage r (k+2)) j) ∧
      Flow r (k+2) (k+2+5*m) (TfWrite slot) ∧
      (∀ j < m, memLoad (r.state (k+2+5*m)).cpu.external (tfWord slot j) 64 =
        memLoad (r.state k).cpu.external (tfWord srcSlot j) 64) := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact ⟨by simpa using p2.dest, rax2, fun _ _ _ => rfl, .refl, fun _ lt => by omega⟩
    | succ m ih =>
      obtain ⟨hM, raxM, regM, flM, copiedM⟩ := ih (by omega)
      have flToM := flPre.trans flM
      have hHere : Reached r (k+2+5*m) root 0x2014c0 := by
        simpa [show m < 22 by omega] using hM
      obtain ⟨hNext, raxN, regN, flN, atM, otherM⟩ := tfCopyStep o hHere
        ((regM 12 (by decide) (by decide)).trans ((keep 12 (by decide)).trans child))
        ((regM 3 (by decide) (by decide)).trans ((keep 3 (by decide)).trans parent))
        raxM (by omega) (live.flow flToM)
      rw [show k + 2 + 5 * (m + 1) = k + 2 + 5 * m + 5 by omega]
      refine ⟨hNext, raxN, fun j n0 n1 => (regN j n0 n1).trans (regM j n0 n1), flM.trans flN, ?_⟩
      intro j hj
      by_cases eq : j = m
      · subst j
        exact atM.trans (sourceUnchanged ne flToM (by omega))
      · exact (otherM j (by omega) eq).trans (copiedM j (by omega))
  obtain ⟨hEnd, _, regEnd, flLoop, copiedAll⟩ := loop 22 (Nat.le_refl _)
  rw [ite_eq_right (by decide)] at hEnd
  refine ⟨hEnd,?_,flPre.trans flLoop,copiedAll⟩
  intro j hj
  have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
  have n1 : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hj
  exact (regEnd j n0 n1).trans (keep j n0)

end Channel
end JobChannel.HTTPS.Agent.Low
