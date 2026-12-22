import Kernel.Proofs.ProcessNmi
import Kernel.Proofs.AssemblyMatchedTargets
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.VisitTxSendRow
import Kernel.Proofs.NetRunPendingDenialFaultScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k l : Nat} {i : Fin 16}

theorem family : MatchedFamily :=
  ⟨SlotModel.ProcessRun.Family.execLive, SlotModel.NetRow.VisitTx.txLive⟩

theorem replay (boot : Booted pin w e b) : Refinement.Match e sig b :=
  Refinement.Replays.matchRun (Refinement.GuardRule.replays family.guards) boot

theorem visit (boot : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (user : ProcessView.User (traceWith e sig b) k i) :
    Here w e sig b k (Checked.Execution.traceWith e sig b k) ∧
    LaterUser w e sig b k (Checked.Execution.traceWith e sig b k) i := by
  have sim : Refinement.Match e sig b := replay boot
  unfold ProcessView.User at user
  rw [sim.state cov] at user
  rcases (family.work.physical.user boot (sim.covered.mp cov) user.1).hit with
    ⟨p,v,src⟩ | ⟨priv,_,_⟩
  · have same : v = i := Option.some.inj (src.user.cpu.ready.slot.active.symm.trans user.2)
    subst v
    exact ⟨p,src⟩
  have bad := priv.symm.trans user.1
  contradiction

theorem ready (boot : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (user : ProcessView.User (traceWith e sig b) k i) :
    UserRun.Ready i (traceWith e sig b k) := by
  have sim : Refinement.Match e sig b := replay boot
  rw [sim.state cov]
  exact (visit boot cov user).2.user.cpu.ready

theorem backed (boot : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (user : ProcessView.User (traceWith e sig b) k i) :
    ∀ p, (c6iMetalLayout.slotRange i).contains p →
      (PhysicalMemory.read (traceWith e sig b k).cpu.external p).isSome :=
  (ready boot cov user).memory.slots i

theorem root (boot : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (user : ProcessView.User (traceWith e sig b) k i) :
    (traceWith e sig b k).cpu.CR3 = c6iMetalLayout.slotPml4 i :=
  (ready boot cov user).slot.root

def Issue (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) : Prop :=
  PhysicalEntry LiveQueueVisits w e sig b k i ∧ ∃ n ip, IssuedCall w e sig b k i n ip

def Fault (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) : Prop :=
  PhysicalEntry LiveQueueVisits w e sig b k i ∧
  UserRun.AtTrap w sig (k+1) i (Checked.Execution.traceWith e sig b (k+1))

theorem classify (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (user : ProcessView.User (traceWith e sig b) k i) :
    (ProcessView.Call pin (traceWith e sig b) i k ∧ Issue w e sig b k i) ∨
    (¬ ProcessView.Call pin (traceWith e sig b) i k ∧
      (Fault w e sig b k i ∨ ∀ l, ProcessView.Next (traceWith e sig b) i k l →
        ProcessView.Resume pin e sig b i k l)) := by
  have sim : Refinement.Match e sig b := replay boot
  have pre := cov.mono (Nat.le_succ k)
  obtain ⟨p,src⟩ := visit boot pre user
  have eq : ProcessView.Call pin (traceWith e sig b) i k ↔
      Transport.entered pin (Checked.Execution.traceWith e sig b) k i := by
    unfold ProcessView.Call Transport.entered
    rw [sim.state pre,sim.state cov]
  rw [eq]
  have step : UserRun.Step w e sig b k (Checked.Execution.traceWith e sig b k) i :=
    (src.user.cpu.stepCases p src.user.system.tables).elim id
      ((src.decodeStack p).mpr (familyDecode p src))
  rcases step.outcome with gap | ⟨y,o,tr⟩
  · exact (sim.covered.mp cov k (Nat.lt_succ_self _) gap).elim
  obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
  subst y o
  have log := tr.userEdge p step.checked src.user.system.device.boundary
  rcases tr.route with (cpu | fault | ⟨_,_,issue⟩) | ⟨z,r,irq⟩
  · refine .inr ⟨fun h => ?_,.inr ?_⟩
    · have bad := cpu.ready.slot.user.cpl.symm.trans h.2.2.1
      contradiction
    intro l next
    have again : ProcessView.User (traceWith e sig b) (k+1) i := by
      unfold ProcessView.User
      rw [sim.state cov]
      exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
    have order := next.order
    have bound := Nat.le_of_not_lt (fun lt => next.away (k+1) (Nat.lt_succ_self _) lt again)
    exact .inl (by omega)
  · have mid := hereNext p tr.edge log.run log.control (.trap src.user p.atIndex tr fault)
    refine .inr ⟨fun h => ?_,.inl ⟨family.entry mid src log,fault⟩⟩
    obtain ⟨v,hv,rip,_⟩ := fault.trap.target
    exact RunGuardCold.idt_ne_lstar _ (rip.symm.trans h.2.2.2.1)
  · have call := src.user.issuedAt p tr issue
    have mid := hereNext p tr.edge log.run log.control (.syscall src.user p.atIndex call)
    exact .inl ⟨call.start.origin.entered,family.entry mid src log,_,_,call⟩
  · refine .inr ⟨fun h => ?_,.inr fun l next => irq.processResume sim pre (sim.state pre) next⟩
    have miss : (Checked.Execution.traceWith e sig b (k+1)).cpu.RIP ≠ Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip := by
      rw [irq.trip.delivery.rip]
      decide
    exact miss h.2.2.2.1

theorem issued (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (call : ProcessView.Call pin (traceWith e sig b) i k) : Issue w e sig b k i :=
  ((classify boot cov ⟨call.1,call.2.1⟩).resolve_right (fun h => h.1 call)).2

end Kernel.Proofs.Direct.ProcessBoundary
