import Kernel.Proofs.AssemblyDenialVisits
import Kernel.Proofs.RunGuardAdminCount
import Kernel.Proofs.RunServiceCpuDma
import Kernel.Proofs.NicBarNetTxSentAt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NetRow (SentAt)
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {v : Fin 16}

theorem userLedger
    (log : UserRun.UserEdge w e sig b v k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (tx : Tx.txDoorbellWrites (obsWith e sig b k) = [])
    (sent : SentAt w e sig b k) (bal : Ledger w e sig b k) : Ledger w e sig b (k+1) := by
  have counts := UserRun.counters (c := traceWith e sig b k)
    (d := traceWith e sig b (k+1)) log.frame
  refine ⟨Nat.le_trans (Nat.le_of_eq counts.1) bal.frames,
    Nat.le_trans (Nat.le_of_eq counts.2) bal.bytes,AdminCount.user bal.admin log,?_⟩
  intro t lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prior | rfl
  · exact bal.prior _ prior
  refine ⟨fun bell => (bell tx).elim,?_⟩
  intro nonempty
  obtain ⟨j,p,f,out,rank,frames,owed⟩ := sent nonempty
  exact ⟨j,p,0,f,out.time,out.pub,rank,frames,out.bytes,owed⟩

theorem userService (p : Here w e sig b k (traceWith e sig b k))
    (u : Assembly.User w e sig b k (traceWith e sig b k) v)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (ret : UserRun.Attempt w e sig k (traceWith e sig b k) v) :
    RunIngress.ServiceAt e (steppedWith e sig b k) := by
  obtain ⟨_,step,_⟩ := retired_iff.mp edge
  obtain ⟨history,debt,hw⟩ := u.system.device.boundary.facts
  exact history.service p.boot u.system.device.scheduled.raised hw debt step (ret.retired step).writes.nic

theorem LocalStep.user (p : Here w e sig b k (traceWith e sig b k))
    (u : Assembly.User w e sig b k (traceWith e sig b k) v)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (log : UserRun.UserEdge w e sig b v k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (bal : Ledger w e sig b k) (clock : ClockCut e sig b k (traceWith e sig b k))
    (sent : SentAt w e sig b k) :
    LocalStep w e sig b k k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) := by
  have user := u.cpu.ready.slot.user.cpl
  have chk := (log.user user).1
  have boundary := Boundary.ofUser p u chk.attempt
  obtain ⟨_,step,_⟩ := retired_iff.mp edge
  have cpu := RunService.CpuDma.user (chk.attempt.retired step)
  have tx : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [log.quiet.2.2]
    rfl
  have code : ∀ j : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr j) := by decide
  have down : Tx.nicOffline lm (traceWith e sig b k) →
      Tx.nicOffline lm (traceWith e sig b (k+1)) :=
    fun off => (MacLog.flag_frame fun j => log.frame _ (.inl (code j))).trans off
  have service := userService p u edge chk.attempt
  have quarantine := EgressRun.Quarantined.step cpu p.boot step tx down (service.targets step)
  have counts := UserRun.counters (c := traceWith e sig b k)
    (d := traceWith e sig b (k+1)) log.frame
  have next := userLedger log tx sent bal
  have cal := clock (.inl user) ⟨k,Nat.le_refl _,user⟩
  refine ⟨fun _ => rfl,userLedger log tx sent,(cal.user log).cut,fun pid => pid.user log,?_⟩
  intro denial
  refine ⟨.inl ⟨v,user,chk⟩,boundary,Nat.le_of_eq counts.1.symm,Nat.le_of_eq counts.2.symm,
    next.frames,next.bytes,next.admin,quarantine,fun bad => (bad tx).elim,sent,denial,
    fun _ => ⟨counts.1,counts.2,log.quiet,log.uart⟩,
    UserRun.StoreBound.ioStores (w := w) p.boot.1 log.stores _ _,?_,service,.user user⟩
  intro evt mem
  rw [log.quiet.2.2] at mem
  contradiction

theorem userTransfer (u : Assembly.User w e sig b k (traceWith e sig b k) v)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (log : UserRun.UserEdge w e sig b v k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (post : (traceWith e sig b (k+1)).cpu.CPL = 3) :
    Transfer (traceWith e sig b) k (k+1) := by
  rintro i (call | ⟨wait,away⟩) _
  · have kernel := call.1.2.2.1
    rw [post] at kernel
    contradiction
  have ne : i ≠ v := by
    intro eq
    subst i
    exact away ⟨u.cpu.ready.slot.user.cpl,u.cpu.ready.slot.active⟩
  have fr := PeerFrame.user u (.snoc (.zero _ _) edge log) ne
  refine ⟨fun here => (ne (Option.some.inj (here.2.symm.trans log.active))).elim,fun _ => ?_⟩
  exact ⟨fr.state.trans wait.1,wait.2.peer fr⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
