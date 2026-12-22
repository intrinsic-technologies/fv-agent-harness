import Kernel.Proofs.RunGuardPhysicalScanPlan
import Kernel.Proofs.AssemblyPhysicalLeaf
import Kernel.Proofs.ScheduleRunParkLanding

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Direct.LoaderBoundary (AvoidCert Avoids)
open NetRun.DenialVisit (Widen PassiveBytes)
open SlotModel.Schedule (Locals current setOwner AtCall AtRestore)
open SlotModel.SysTransition (slotNum)
open ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000
set_option pp.structureInstances false

scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.same_root
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.IdleChosen.same_root
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.save_before_load
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.IdleChosen.save_before_load
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.restore_call
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.test_current
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.root_call
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.segments_call
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.zero_ax
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.fs_args
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.gs_args

abbrev ParkInstallCert := AvoidCert (Widen Registry.PC.Journal.kept) ScanLog.Mark

theorem parkNarrow {n : Nat} {x : View} {Q : View → Prop} (h : ScanLog.Cert n x Q) :
    ParkInstallCert n x Q := by
  apply AvoidCert.mono h
  rintro p (mem | guard | pid | clock | budget | admin)
  · exact .inl mem
  · exact ScanLog.guardBytes guard
  · exact ScanLog.counter pid
  · exact ScanLog.clock clock
  · exact ScanLog.budget budget
  exact ScanLog.admin admin

theorem parkOwnerStore (v : BitVec 32) :
    Avoids (Widen Registry.PC.Journal.kept) (Write.store 0x20d1f8 v).journal := by
  have old := SlotModel.Schedule.Journal.control (a := 0x20d1f8) (v := v) (by decide)
  refine .store old.1 ?_ (by decide)
  intro p hp hit
  unfold Window at hp
  simp only [BitVec.reduceToNat] at hp
  rcases hit with mem | (cur | ⟨i,role⟩) | pid | (mhz | time) | amount | admin
  · have := SlotModel.Schedule.Journal.bounds mem
    omega
  · unfold Window at cur
    omega
  · unfold Window at role
    omega
  · unfold Window at pid
    omega
  · unfold Window at mhz
    omega
  · unfold Window at time
    omega
  · unfold NetRun.BudgetBytes Window at amount
    omega
  · unfold Window at admin
    omega

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (.thmInfo th) := env.find? ``SlotModel.Schedule.Journal.write_owner
    | throwError "Missing owner store"
  let replay := fun (e : Expr) => e.replace fun t =>
    if t.isAppOfArity ``SlotModel.SysTransition.History.stamp 5 then
      let args := t.getAppArgs
      let miss := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
      some (mkApp4 (mkConst ``ScanLog.stamp) args[0]! args[1]!
        (mkAppN (mkConst ``Registry.PC.Mx.mark) args) miss)
    else if t.isAppOfArity ``SlotModel.Schedule.Journal.control 3 then
      some (mkApp (mkConst ``parkOwnerStore) t.getAppArgs[1]!)
    else if t.isConstOf ``SlotModel.Schedule.Journal.Proof then some (mkConst ``ParkInstallCert)
    else if t.isConstOf ``SlotModel.Schedule.Journal.records then
      some (mkApp (mkConst ``Widen) (mkConst ``Registry.PC.Journal.kept))
    else if t.isConstOf ``SlotModel.SysTransition.History.Site then some (mkConst ``ScanLog.Mark)
    else none
  liftCoreM (addDecl (.thmDecl {
    name := `Kernel.Proofs.Direct.RunGuardCold.parkWriteOwner
    type := replay th.type
    value := replay th.value
    levelParams := th.levelParams }))

variable {i : Fin 16} {x : View}

theorem parkOwnerCall (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (ne : current x.ram ≠ (slotNum i).setWidth 32)
    (read : memLoad x.ram (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    ParkInstallCert 5 x
      (AtCall i (setOwner x.ram i) 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i)) := by
  have diff : current (setOwner x.ram i) ≠ (slotNum i).setWidth 32 := by
    unfold current setOwner
    rw [read_past _ _ _ _ _ (by decide)]
    exact ne
  have field : memLoad (setOwner x.ram i) (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i := by
    unfold setOwner
    refine (read_past _ _ _ _ _ ?_).trans read
    unfold Separate
    rw [field_nat i (off := 728) (by decide)]
    simp only [BitVec.reduceToNat]
    omega
  apply AvoidCert.bind (k := 4)
    (parkWriteOwner pc sp saved)
  intro a ha
  apply AvoidCert.bind (k := 2)
    (parkNarrow (ScanLog.Checked.SlotModel.Schedule.test_current ha))
  intro u hu
  exact parkNarrow (ScanLog.Checked.SlotModel.Schedule.root_call hu diff field)

theorem parkSelfOwner {a : View} (pc : a.pc = 0x201f90) (sp : a.regs[4] = 0x123ff20)
    (saved : Locals i a.regs) (cur : current a.ram = (slotNum i).setWidth 32) :
    ParkInstallCert 3 a (AtRestore i (setOwner a.ram i)) := by
  have same : current (setOwner a.ram i) = (slotNum i).setWidth 32 := by
    unfold current setOwner
    rw [read_past _ _ _ _ _ (by decide)]
    exact cur
  apply AvoidCert.bind (k := 2)
    (parkWriteOwner pc sp saved)
  intro y written
  exact AvoidCert.weaken
    (parkNarrow (ScanLog.Checked.SlotModel.Schedule.test_current written))
    fun _ test => test.hit same

end Kernel.Proofs.Direct.RunGuardCold
