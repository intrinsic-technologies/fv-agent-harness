import Kernel.Proofs.ProcessOutSchedulePositions
import Kernel.Proofs.ProcessOutScheduleReturn
import Kernel.Proofs.ProcessOutScheduleProof

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.SysTransition (CanResume)
open ProcessSwitch (InvalidReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k t n : Nat} {i : Fin 16} {ip sp ret : Addr}
  {R : Relation} {T : Target}

theorem betweenTable : TableLaw Between := by
  intro s j fr
  apply inodeUpdate
  apply fr.mono
  intro p hp
  unfold Window at hp
  exact .inl (.inr (by omega))

variable [Kernel.Proofs.NetworkConfig]

theorem rejectOf (h : RejectCuts) : RejectCutsOf Between T := by
  constructor
  · intro w e sig b i ret k x t p bad cov le away _
    exact h.ordinary p bad cov le away
  intro w e sig b m z i ret k x t p scan allowed run bad cov le away _
  exact h.fault p scan allowed run bad cov le away

theorem throughUser (rules : RowRelation R) (tables : PositionLaw R)
    {P : Check} {Q : Resume.Post} (plan : Resume.PlanCost e sig P n k x Q)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (le : k ≤ t) (away : Away e sig b k t)
    (frame : ∀ {j a c o}, P j a c o → Frame PositionBytes a.cpu.external c.cpu.external)
    (exit : ∀ {l y}, Q l y → y.cpu.CPL = 3) : R (traceWith e sig b) k t := by
  rcases rules.progress plan actual cov le (fun s => tables (frame s)) with
    done | ⟨l,y,lo,hi,_,act,out⟩
  · exact done
  apply False.elim
  apply away l (by omega) hi
  rw [act]
  exact exit out

theorem ordinarySaved (rules : RowRelation R) (tables : PositionLaw R)
    (p : AnswerRestore w e sig b i ret k x) (ok : CanResume i x.cpu.external)
    (le : k ≤ t) (away : Away e sig b k t) : R (traceWith e sig b) k t := by
  obtain ⟨cov,act,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert := Return.Checked.SlotModel.SysTransition.FastSelection.reload p.start ok
  have plan := ReturnLog.savedPlan p Return.input (Return.filtered cert)
  refine throughUser rules tables plan act cov le away ?_ (fun hit => hit.2.ready.slot.user.cpl)
  rintro _ _ _ _ (tick | last)
  · rintro q (tab | pool)
    · exact tick.frame q (positionKept tab)
    exact kernelPool p.boot.1 tick.kernel q pool
  exact positionStable p.boot.1 last.2.stable

theorem ordinaryFresh (rules : RowRelation R) (tables : PositionLaw R)
    (p : ParkLanding w e sig b i ret k x)
    (ctx : RoleLoader.Context x.cpu.external i ip sp) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (le : k ≤ t) (away : Away e sig b k t) : R (traceWith e sig b) k t := by
  obtain ⟨cov,act,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert : Return.Cert 156 (view x) (ReturnLog.TransferFrame i ret ip sp (view x)) := by
    have r := p.start
    rcases p.allowed with rfl | rfl
    · exact Return.Checked.SlotModel.Schedule.fresh_return (x := view x)
        r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
    exact Return.Checked.SlotModel.Schedule.restart_return (x := view x)
      r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
  have plan := ReturnLog.freshPlan (k := k) (sig := sig) p.boot.2.1 p.selected
    p.ordinary lo Return.input (Return.filtered cert)
  refine throughUser rules tables plan act cov le away ?_ ?_
  · rintro _ _ _ _ (tick | last)
    · rintro q (tab | pool)
      · exact tick.frame q (positionKept tab)
      exact kernelPool p.boot.1 tick.kernel q pool
    exact positionStable p.boot.1 last.2.stable
  rintro _ _ ⟨_,_,_,_,_,_,_,_,_,_,out,_⟩
  exact out.ready.slot.user.cpl

theorem ordinaryLanding (rules : RowRelation R) (tables : PositionLaw R)
    (p : ParkLanding w e sig b i ret k x) (le : k ≤ t) (away : Away e sig b k t) :
    R (traceWith e sig b) k t ∨ InvalidReply i x := by
  cases (p.peers i (.inl p.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (wait.symm.trans p.run) (by decide)
  | fresh _ ctx lo hi => exact .inl (ordinaryFresh rules tables p ctx lo hi le away)
  | saved _ reply =>
    by_cases ok : CanResume i x.cpu.external
    · exact .inl (ordinarySaved rules tables (p.saved reply) ok le away)
    exact .inr ⟨reply,ok⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
