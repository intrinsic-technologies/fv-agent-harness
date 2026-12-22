import Kernel.Proofs.ProcessSwitchRoutes
import Kernel.Proofs.ProcessSwitchKill
import Kernel.Proofs.ProcessSwitchExitPeer
import Kernel.Proofs.ProcessSwitchExecPeer
import Kernel.Proofs.ProcessSwitchVm
import Kernel.Proofs.ProcessForkReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessKill (killCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

theorem forkCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : (regRax (traceWith e sig b j).cpu).toNat = 22)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    SurvivingCut w e sig b j i ip l := by
  obtain ⟨t,m,a,tm,ml,app,_,words,ans,peers,_⟩ :=
    ProcessFiles.forkReceipt entry call nr lt user
  exact ⟨call.start,m,a,_,Nat.lt_trans app.order tm,ml,ans,words,
    fun v ne live _ => (peers v ne live).1.mono fun _ hp => hp.survivor⟩

theorem preservesIssues (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    PreservesIssues w e sig b i j l := by
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  intro addr r status kind t v n ip jt tl ne entry call old
  rcases callRoutes entry call tl user with cut | vm | fork | exec | exit | kill
  · exact fromCallCut cut entry ne kind old
  · exact vmPeerCut entry call vm ne kind old tl user
  · exact (forkCut entry call fork tl user).peer entry ne kind old jt cov next
  · exact execPeerCut entry call exec ne kind old tl user
  · exact exitPeerCut entry call exit ne kind old tl user
  exact (killCut entry call (BitVec.eq_of_toNat_eq kill) tl user).peer entry ne kind old jt cov next

theorem registerCases (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j) :
    let s := Kernel.Spec.Execution.traceWith e sig b
    (ProcessView.Registers s j l ∧ FetchClear (s l)) ∨
      (ProcessView.nr s j = 23 ∧
        (∃ t, j < t ∧ t < l ∧ (s t).cpu.RIP = ProcessView.link.execCloexecPc ∧
          (s t).cpu.GPR[7] = Transport.proc ProcessView.link i) ∧
        ∃ m, j < m ∧ m ≤ l ∧ SlotModel.ProcessRun.Family.ExecFreshVisit w e sig b j i m
          (traceWith e sig b m)) := by
  have lt := next.order
  have sim := ProcessBoundary.replay (sig := sig) boot
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨entry,_,addr,issued⟩ := ProcessBoundary.issued boot (cov.mono lt) call
  have calls := preservesIssues boot cov next
  rcases callRoutes entry issued lt user with cut | vm | fork | exec | exit | kill
  · exact .inl (cut.registers cov next calls)
  · rcases vmCut entry issued vm lt user with cut | cut
    · exact .inl (cut.registers cov next calls)
    exact .inl (cut.registers cov next calls)
  · exact .inl ((forkCut entry issued fork lt user).registers cov next calls)
  · rcases execCut entry issued exec lt user with cut | ⟨m,d,jm,ml,actual,stop⟩
    · exact .inl (cut.registers cov next calls)
    subst d
    rcases stop with ⟨fresh,t,a,jt,tm,commit⟩ | ⟨dead,_⟩
    · refine .inr ⟨?_,?_,m,jm,ml,fresh⟩
      · unfold ProcessView.nr
        rw [sim.state (cov.mono (Nat.le_of_lt lt))]
        exact exec
      obtain ⟨p,jp,pl,hit⟩ := execCloexec boot commit jt (Nat.le_trans tm ml) user
      exact ⟨p,jp,pl,by rw [sim.state (cov.mono (Nat.le_of_lt pl))]; exact hit⟩
    exact (dead.2.2 (nextLive boot cov next m (Nat.le_of_lt jm) ml)).elim
  · obtain ⟨m,jm,ml,dead⟩ := exitDead boot entry.src issued exit lt user
    exact (dead (nextLive boot cov next m (Nat.le_of_lt jm) (Nat.le_of_lt ml))).elim
  exact .inl ((killCut entry issued (BitVec.eq_of_toNat_eq kill) lt user).registers cov next calls)

end Kernel.Proofs.Direct.ProcessSwitch
