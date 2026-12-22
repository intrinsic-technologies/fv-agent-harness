import Kernel.Proofs.ChildCreatePeerArch
import Kernel.Proofs.ChildCreatePeerChdir
import Kernel.Proofs.ChildCreatePeerCopy
import Kernel.Proofs.ChildCreatePeerDispatch
import Kernel.Proofs.ChildCreatePeerExec
import Kernel.Proofs.ChildCreatePeerExit
import Kernel.Proofs.ChildCreatePeerFault
import Kernel.Proofs.ChildCreatePeerFcntl
import Kernel.Proofs.ChildCreatePeerFstat
import Kernel.Proofs.ChildCreatePeerGetcwd
import Kernel.Proofs.ChildCreatePeerKill
import Kernel.Proofs.ChildCreatePeerNet
import Kernel.Proofs.ChildCreatePeerOpen
import Kernel.Proofs.ChildCreatePeerPaths
import Kernel.Proofs.ChildCreatePeerPipe
import Kernel.Proofs.ChildCreatePeerPoll
import Kernel.Proofs.ChildCreatePeerPublish
import Kernel.Proofs.ChildCreatePeerSimple
import Kernel.Proofs.ChildCreatePeerStat
import Kernel.Proofs.ChildCreatePeerUser
import Kernel.Proofs.ChildCreatePeerVector
import Kernel.Proofs.ChildCreatePeerVm
import Kernel.Proofs.ChildCreatePeerWait
import Kernel.Proofs.ChildCreateRunnable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)

private theorem numbers (n : Nat) :
    n < 4 ∨ n = 4 ∨ (n = 5 ∨ n = 28) ∨ n = 6 ∨ n = 7 ∨ (n = 8 ∨ n = 9) ∨
    (10 ≤ n ∧ n ≤ 15) ∨ n = 16 ∨ n = 17 ∨ (18 ≤ n ∧ n ≤ 20) ∨ n = 21 ∨
    n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 29 ∨ n = 30 ∨
    n = 31 ∨ (n = 32 ∨ n = 33) ∨ ((n = 34 ∨ n = 35) ∨ n = 36) ∨ 37 ≤ n := by
  omega

variable [Kernel.Proofs.NetworkConfig]

private theorem peerCall {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  let s := Checked.Execution.traceWith e sig b
  have num : ProcessView.nr s d = (traceWith e sig b d).cpu.GPR[0].toNat := by
    rw [(ProcessBoundary.replay (sig := sig) hb).state (cov.mono (Nat.le_of_lt lt))]
    rfl
  have simple (h : ProcessView.nr s d = 6 ∨ ProcessView.nr s d = 31 ∨
      Assembly.Slice.Refused (ProcessView.nr s d) s d) :=
    Exclusive.simpleVisit keep hb cov lt call other
      (h.imp_right (fun g => g.imp_right Or.inl)) user gap live run old
  rcases numbers (traceWith e sig b d).cpu.GPR[0].toNat with
    io | op | release | seek | fs | st | path | cd | cwd | vm | arch | fork | ex | wait |
    quit | kill | pipe | flags | poll | pid | copy | service | unknown
  · exact Exclusive.ioVisit keep hb cov lt call io other user gap live run old
  · exact Exclusive.openVisit keep hb cov lt call op other user gap live run old
  · have member : (traceWith e sig b d).cpu.GPR[0].toNat ∈ [5,28] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using release
    exact Exclusive.releaseVisit keep hb cov lt call other member user gap live run old
  · exact simple (.inl (num.trans seek))
  · exact Exclusive.fstatVisit keep hb cov lt call fs user gap live run old
  · exact Exclusive.statVisit keep hb cov lt call st user gap live run old
  · exact Exclusive.pathVisit keep hb cov lt call path user gap live run old
  · exact Exclusive.chdirVisit keep hb cov lt call cd user gap live run old
  · exact Exclusive.getcwdVisit keep hb cov lt call cwd user gap live run old
  · exact Exclusive.vmVisit keep hb cov lt call vm user gap live run old
  · exact Exclusive.archVisit keep hb cov lt call other arch user gap live run old
  · exact Exclusive.forkVisit keep hb cov lt call other fork user gap live run old
  · exact Exclusive.execVisit keep hb cov lt call ex other user gap live run old
  · exact Exclusive.waitVisit keep hb cov lt call wait other user gap live run old
  · exact Exclusive.exitVisit keep hb cov lt call other quit user gap live run old
  · exact Exclusive.killVisit keep hb cov lt call kill other user gap live run old
  · exact Exclusive.pipeVisit keep hb cov lt call pipe user gap live run old
  · exact Exclusive.fcntlVisit keep hb cov lt call flags other user gap live run old
  · exact Exclusive.pollVisit keep hb cov lt call poll other user gap live run old
  · exact simple (.inr (.inl (num.trans pid)))
  · exact Exclusive.clockRandomVisit keep hb cov lt call copy user gap live run old
  · by_cases svc : Transport.service KernelLinkMap.pinned s d
    · exact Exclusive.serviceVisit keep hb cov lt call service svc user gap live run old
    exact simple (.inr (.inr (.inr ⟨by rw [num]; exact service,svc⟩)))
  exact simple (.inr (.inr (.inl (by rw [num]; exact unknown))))

theorem coveredPeerTables (slots : ApproachFrame) (exclusive : ApproachExclusive)
    (frame : WorkerHistory) : PeerTables := by
  apply peerTablesFromVisits slots exclusive frame
  intro w e sig b d j hb cov
  dsimp only
  intro lt start user gap away live run q old
  rcases Exclusive.peerUser hb cov lt start user gap away run old with
    done | ⟨p,other,call | fault⟩
  · exact done
  · exact peerCall exclusive hb cov lt call other user gap live run old
  exact Exclusive.faultVisit exclusive hb cov lt fault other user gap live run old

end Kernel.Proofs.Direct.ChildCreate
