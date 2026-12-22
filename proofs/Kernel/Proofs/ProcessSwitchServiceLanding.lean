import Kernel.Proofs.ProcessSwitchServiceExit
import Kernel.Proofs.ProcessSwitchLanding
import Kernel.Proofs.ProcessSwitchInstall
import Kernel.Proofs.RunGuardPhysicalGuard

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ReturnLog (TransferFrame)
open Registry.PC.ReturnJournal (Extra)
open SlotModel.SysTransition (ExitRecord CanResume procWord)
open SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {k j l : Nat} {v : Fin 16} {ret p : Addr}

def ServiceInterval (s : TraceStates) (k j : Nat) : Prop :=
  ∀ r, k ≤ r → r ≤ j →
    (s r).cpu.CPL = 0 ∧ Transport.active (s r) 0 ∧ Transport.live ProcessRun.lm (s r) 0

theorem ServiceInterval.tail {s : TraceStates} (old : ServiceInterval s k j) (kl : k ≤ l) :
    ServiceInterval s l j := fun r lr => old r (Nat.le_trans kl lr)

variable [Kernel.Proofs.NetworkConfig]

private theorem landingByte (land : ParkLanding w e sig b 0 ret k x)
    (kj : k ≤ j) (inside : ServiceInterval (traceWith e sig b) k j)
    (region : (c6iMetalLayout.slotRange 0).contains p)
    (diff : peek (traceWith e sig b (j+1)).cpu.external p ≠ peek (traceWith e sig b j).cpu.external p) :
    False := by
  obtain ⟨cov,atX,_⟩ := land.edges.traced (b₀ := b) rfl covered_zero
  have hw := land.boot.1
  have noUser {d c} (kd : k ≤ d) (dj : d ≤ j) (here : traceWith e sig b d = c)
      (user : c.cpu.CPL = 3) : False := by
    have priv := (inside d kd dj).1
    rw [here,user] at priv
    contradiction
  cases (land.peers 0 (.inl land.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (wait.symm.trans land.run) (by decide)
  | @fresh ip sp _ ctx lo hi =>
    have cert : Registry.PC.ReturnJournal.Cert 156 (view x) (TransferFrame 0 ret ip sp (view x)) := by
      have r := land.start
      rcases land.allowed with rfl | rfl
      · exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fresh_return (x := view x)
          r.pc r.saved.off r.saved.tf r.sp land.outer ctx lo hi
      exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return (x := view x)
        r.pc r.saved.off r.saved.tf r.sp land.outer ctx lo hi
    have plan := ReturnLog.freshPlan (k := k) (sig := sig) (P := Extra) land.boot.2.1 land.selected
      land.ordinary lo (fun _ hp => hp.input) (ReturnLog.ofFiltered cert)
    obtain ⟨d,c,kd,dj,_,here,_,_,_,_,_,_,_,_,_,_,entered,_⟩ :=
      beforeByte plan atX cov kj diff fun _ step => by
        rcases step with kernel | last
        · exact SlotModel.ClockRow.checkedOutside kernel.kernel p
            (SlotModel.NanoTime.slot_outside hw 0 p region)
        exact last.2.stable p (SlotModel.NanoTime.slot_outside hw 0 p region).1
    exact noUser (by omega) dj here entered.ready.slot.user.cpl
  | saved _ reply =>
    have answer := land.saved reply
    by_cases ok : CanResume 0 x.cpu.external
    · have cert := Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload
        answer.start ok
      have plan := (ReturnLog.savedPlan (P := Extra) answer (fun _ hp => hp.input)
        (ReturnLog.ofFiltered cert)).map (Q := ExitRecord w e sig 0 (procWord 0 x.cpu.external 19))
        fun _ _ _ _ _ tick => ReturnLog.Saved.record hw tick
      obtain ⟨d,c,kd,dj,_,here,_,cpu⟩ :=
        beforeByte plan atX cov kj diff fun _ step => step.1.1.slot hw 0 p region
      exact noUser (by omega) dj here cpu.ready.slot.user.cpl
    obtain ⟨_,pos,plan⟩ := answer.reclaimOccupied land.resources ok
    obtain ⟨d,c,kd,dj,_,here,out⟩ := beforeByte plan atX cov kj diff
      fun edge step => guardedSlot edge (step.1.guard land.boot rfl edge).1 p region
    have live := (inside d (by omega) dj).2.2
    rw [here] at live
    exact ((out.pick.survivors 0).mp live).1 rfl

theorem servicePick (facts : ParkFacts w e sig b u ret false k x)
    (run : stateWord x.cpu.external v = 1) (choice : ParkChoice v ret (view x))
    (kj : k ≤ j) (inside : ServiceInterval (traceWith e sig b) k j)
    (region : (c6iMetalLayout.slotRange 0).contains p)
    (diff : peek (traceWith e sig b (j+1)).cpu.external p ≠ peek (traceWith e sig b j).cpu.external p) :
    False := by
  have active := (inside k (Nat.le_refl _) kj).2.1
  change c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b k).cpu.CR3 = some 0 at active
  rw [facts.actual,facts.cr3,Schedule.active_root] at active
  have eq : u = some 0 := active
  subst u
  obtain ⟨allowed,kernel⟩ := facts.origin.resolve_right fun h => by cases h.1
  obtain ⟨_,_,pos,plan⟩ := install facts kernel (allowed.imp_right And.right) choice run
  obtain ⟨d,c,kd,dj,_,actual,inst⟩ := beforeByte plan facts.actual facts.covered kj diff
    fun _ step => step.1.1.1.outside facts.boot.2.1 p
      (SlotModel.NanoTime.slot_outside (w := w) facts.boot.1 0 p region)
  have current := (inside d (by omega) dj).2.1
  change c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b d).cpu.CR3 = some 0 at current
  rw [actual,inst.landing.selected.root,Schedule.active_slot] at current
  have same := Option.some.inj current
  subst v
  exact landingByte inst.landing dj (inside.tail (by omega)) region diff

end Kernel.Proofs.Direct.ProcessSwitch
