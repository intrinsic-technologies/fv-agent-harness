import Kernel.Proofs.RunGuardPhysicalCarry
import Kernel.Proofs.PrepMsrKillStores

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant VisitUserCut DormantFds AtCut PassiveBytes)
open SlotModel.EgressRun.Filter (Template)
open SlotModel.Kill (Family stateWord)
open SlotModel.FaultDispatch.OrphanScan.Physical (Action)
open ProcessRun (RoleBytes fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y g : PlatformState} {j k start : Nat} {i : Fin 16} {o : StepObs}

structure ZombieBefore (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (x y : PlatformState) : Prop where
  zombie : ∀ v : Fin 16, storesAt e (raiseSignal (sig k) x) = (Write.store (fieldAddr v 688) 3#32).journal →
    Frame Inputs (memStore x.cpu.external (fieldAddr v 688) 3#32) y.cpu.external →
    stateWord x.cpu.external v ≠ 0
  parents : ProcessParent.Safe e sig k x y

theorem restoreOrphanFamily {irq : Prop} (act : Action e sig k x y irq)
    (pid : Frame (Window 0x20d1f4 4) x.cpu.external y.cpu.external)
    (before : ZombieBefore e sig k x y) (f : Family x.cpu.external) :
    Family y.cpu.external := by
  rcases act with ⟨_,fr⟩ | ⟨d,allowed,log,fr⟩
  · exact f.frame (fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp)) pid
  cases allowed with
  | quiet => exact f.frame (fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp)) pid
  | detach v => exact f.orphan (b := x) (c := y) (i := v) fr
  | release v => exact f.release (b := x) (c := y) (i := v) fr
  | zombie v => exact f.zombie (b := x) (c := y) (i := v) fr (before.zombie v log fr)
  | status v code =>
    have addr := ProcessRun.field_nat v (by decide : 720 ≤ 912)
    apply f.frame _ pid
    refine Frame.trans ?_ (fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp))
    refine Frame.afterWrite _ (fieldAddr v 720) code (Frame.refl _) (by omega) ?_
    rintro p ⟨t,hit⟩ lo hi
    unfold Window at hit
    by_cases eq : t.val = v.val <;> omega

variable [Kernel.Proofs.NetworkConfig]

theorem ReclaimEvent.family (h : ReclaimEvent w e sig i k x y o) (hw : valid w)
    (before : ZombieBefore e sig k x y) (f : Family x.cpu.external) : Family y.cpu.external := by
  have pid := (h.frame hw).accounts.mono (Q := Window 0x20d1f4 4) fun _ hp => .inl hp
  cases h with
  | journal t => exact f.frame (t.frame.mono fun _ hp => .inl (.inl hp)) pid
  | release t => exact f.frame (t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp))) pid
  | unmap t => exact f.frame ((t.frame hw).mono fun _ hp => .inl (.inl hp)) pid
  | orphan t => exact restoreOrphanFamily t.action pid before f

theorem TrapReapEvent.family (h : TrapReapEvent w e sig g i k x y o) (hw : valid w)
    (before : ZombieBefore e sig k x y) (f : Family x.cpu.external) : Family y.cpu.external := by
  have pid := (h.frame hw).accounts.mono (Q := Window 0x20d1f4 4) fun _ hp => .inl hp
  cases h with
  | release t => exact f.frame (t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp))) pid
  | unmap t => exact f.frame ((t.frame hw).mono fun _ hp => .inl (.inl hp)) pid
  | orphan t => exact restoreOrphanFamily t.action pid before f
  | pop t => exact f.frame (t.control.1.1.1.2.2.mono fun _ hp => .inl (.inl hp)) pid
  | scan t => exact f.frame ((t.frame hw).mono fun _ hp => .inl (.inl hp)) pid

theorem RankedTick.family (h : RankedTick w e sig k x y o) (hw : valid w)
    (before : ZombieBefore e sig k x y) (f : Family x.cpu.external) : Family y.cpu.external := by
  have pid := (h.frame hw).accounts.mono (Q := Window 0x20d1f4 4) fun _ hp => .inl hp
  cases h with
  | saved t | fresh t =>
    rcases t with step | last
    · exact f.frame (step.frame.mono fun _ hp => .inl (.inl hp)) pid
    exact f.frame (last.2.stable.mono fun _ hp =>
      Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp))) pid
  | reclaim t => exact t.family hw before f
  | scan t => exact f.frame (t.frame.mono fun _ hp => .inl (.inl hp)) pid
  | retry t => exact f.frame ((t.frame hw).mono fun _ hp => .inl (.inl hp)) pid
  | install t => exact f.frame t.1.1.2.roles pid

end Kernel.Proofs.Direct.RunGuardCold
