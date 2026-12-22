import Kernel.Proofs.ProcessRunKillScanRow
import Kernel.Proofs.ProcessRunKillVisit

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep ScheduledAnswer
  AnswerAt Origin GuardBytes OutsideCall slotNum)
open Kernel.Proofs.Direct.KeyHandoff (GuardCheck)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def ScanCall (s : TraceStates) (k : Nat) (i : Fin 16) : Prop :=
  ((s k).cpu.GPR[6] = 9 ∨ (s k).cpu.GPR[6] = 0) ∧ ¬ BadPid (s k).cpu.GPR[7] ∧
  ∀ t, ¬ Victim (s k).cpu.external ((s k).cpu.GPR[7].setWidth 32) (entryAddr i) (s k).cpu.GPR[6] t

def ScanAnswer (s : TraceStates) (k : Nat) (i : Fin 16) (r : Addr) : Prop :=
  ScanResult (s k).cpu.external ((s k).cpu.GPR[7].setWidth 32) (entryAddr i) (s k).cpu.GPR[6] r

def scanTotal (s : TraceStates) (k : Nat) (i : Fin 16) : Nat :=
  185 + ((11 + (((if (s k).cpu.GPR[6] = 9 then 2 else 5) +
    scanCost (s k).cpu.external ((s k).cpu.GPR[7].setWidth 32) (entryAddr i) (s k).cpu.GPR[6]) + 9)) + 14)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n : Nat}
  {b : PlatformState} {i : Fin 16} {ip : Addr} {s : TraceStates} {x : View}

theorem scanTotal_bound : 225 ≤ scanTotal s j i := by
  unfold scanTotal scanCost
  split <;> omega

theorem row_field {k : Nat} (hk : k < 16) (off : Nat) (ho : off ≤ 8) :
    scanRow k + BitVec.ofNat 64 (0x20d4c0 + off) = fieldAddr ⟨k,hk⟩ (688 + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [field_nat ⟨k,hk⟩ (by omega)]
  simp [scanRow,BitVec.toNat_add] <;> omega

variable [Kernel.Proofs.NetworkConfig]

theorem origin_table (o : Origin s j i ip x) : TableEq (s j).cpu.external x.ram (entryAddr i) := by
  have word : ∀ {k : Nat} (hk : k < 16) (off : Nat), off ≤ 8 →
      memLoad x.ram (scanRow k + BitVec.ofNat 64 (0x20d4c0 + off)) 32 =
        memLoad (s j).cpu.external (scanRow k + BitVec.ofNat 64 (0x20d4c0 + off)) 32 := by
    intro k hk off ho
    rw [row_field hk off ho]
    exact o.guards.load (n := 32)
      ((role_inside ⟨k,hk⟩ (off := 688 + off) (by omega) (by omega)).mono fun _ hp => .inr hp)
  refine ⟨fun k hk => ⟨(word hk 0 (by omega)).symm,(word hk 4 (by omega)).symm,
    (word hk 8 (by omega)).symm⟩,?_⟩
  exact (o.guards.load (n := 32)
    ((role_inside i (off := 692) (by omega) (by omega)).mono fun _ hp => .inr hp)).symm

theorem kill_answer_scan (o : Origin s j i ip x) (nr : regRax (s j).cpu = 26) (h : ScanCall s j i) :
    SysTransition.History.Safe.Proof (scanTotal s j i) x
      (fun z => ∃ r, KillAnswer i x r z ∧ ScanAnswer s j i r) := by
  have r6 : x.regs[6] = (s j).cpu.GPR[6] := by
    rw [o.regs,Direct.SysTransition.savedRegs_get _ _ 6 (by decide)]
    simp
  have r7 : x.regs[7] = (s j).cpu.GPR[7] := by
    rw [o.regs,Direct.SysTransition.savedRegs_get _ _ 7 (by decide)]
    simp
  have T := origin_table o
  have cost : scanCost x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] =
      scanCost (s j).cpu.external ((s j).cpu.GPR[7].setWidth 32) (entryAddr i) (s j).cpu.GPR[6] := by
    rw [r6,r7]
    exact T.symm.scanCost _ _
  obtain ⟨kind,good,safe⟩ := h
  have good' : ¬ BadPid x.regs[7] := by rw [r7]; exact good
  have safe' : ∀ t, ¬ Victim x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] t := by
    intro t v
    rw [r6,r7] at v
    exact safe t (T.symm.victim v)
  have back : ∀ z, (∃ r, KillAnswer i x r z ∧
      ScanResult x.ram (x.regs[7].setWidth 32) (entryAddr i) x.regs[6] r) →
      ∃ r, KillAnswer i x r z ∧ ScanAnswer s j i r := by
    rintro z ⟨r,ans,res⟩
    rw [r6,r7] at res
    exact ⟨r,ans,T.symm.result res⟩
  unfold scanTotal
  rcases kind with nine | zero
  · rw [ite_eq_left nine,← cost]
    exact (kill_answer_scan9 o nr (r6.trans nine) good' safe').weaken back
  · have ne : ¬ (s j).cpu.GPR[6] = 9 := by rw [zero]; decide
    rw [ite_eq_right ne,← cost]
    exact (kill_answer_scan0 o nr (r6.trans zero) good').weaken back

end Kernel.Proofs.Direct.SlotModel.ProcessKill
