import Kernel.Proofs.ProcessPipeCallProject
import Kernel.Proofs.ProcessPipeCallAttemptOther
import Kernel.Proofs.ProcessPipeCallAttemptPrefix
import Kernel.Proofs.ProcessPipeCallReadResult
import Kernel.Proofs.ProcessPipeCallWriteResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j u n : Nat} {p : Rings.Pipe}
  {i : Slot} {sp ret : Addr}
local notation "run" => traceWith e sig b

theorem writeContract (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (obs : Observed run k n) (first : FirstUser run k)
    (iss : ScalarIssue run k i j p true) (entry : AttemptEntry run i j u p)
    (src : Write.Source w i sp ret (view (run u)))
    (sel : selected (run u).cpu.external i (run u).cpu.GPR[6] p true) :
    AttemptContract w e sig run k n i j u p true sp ret
      (WriteVisit (i ≠ 0) w e sig (view (run u)) i sp ret)
      (fun _ c => HighCert.TrapResult (fun _ => False) w e (run u)
        (ReceiptPost (view (run u)) i (row p) sp ret) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  constructor
  · exact fun _ _ _ _ h => writeCheck h
  · exact fun _ _ h => ⟨writeOutput h.1,h.2⟩
  · exact fun _ _ limit path gap => writePrefix hw sim cov obs iss entry src.toInput limit path gap
  · exact fun _ _ _ path _ lo hi _ _ _ hit => writeSelectedOfCommit hw sim cov sel path lo hi hit
  · intro r _ _ path res blocked t lo hi xs hit
    have small : NotPositive (run r).cpu.GPR[0] := by rw [blocked]; exact .inr (by decide)
    have same := noWriteCount (p := p) src.toInput res.1 small
    exact (WriteVisit.once hw sim cov path src.toInput).noCommit same lo hi hit
  intro r l ran limit path res answer next back
  exact (writeResult hw sim cov obs first entry.before ran back.done limit iss.call iss.endpoint
    iss.number iss.role next entry.boot entry.identity src entry.args iss.tree iss.backing entry.pre
    path res.1 answer back.post back.retained).2

theorem emptyContract (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (iss : ScalarIssue run k i j p false)
    (entry : AttemptEntry run i j u p) (st : SysRead.Stack sp)
    (empty : readSize (view (run u)) i (row p) = 0) :
    AttemptContract w e sig run k n i j u p false sp ret
      (EmptyReadCheck (i ≠ 0) w e sig (run u) i (row p))
      (EmptyReadPost w e (run u) i (row p) sp ret) := by
  constructor
  · exact fun _ _ _ _ h => emptyCheck h
  · exact fun _ _ h => emptyOutput h
  · intro r _ _ path _
    exact ⟨fun _ lo hi _ _ h => (emptyNoCommit hw sim cov empty path lo hi h).elim,
      fun _ lo hi _ _ _ _ _ h _ => (emptyNoCommit hw sim cov empty path lo hi h).elim⟩
  · exact fun _ _ _ path _ lo hi _ _ _ h => (emptyNoCommit hw sim cov empty path lo hi h).elim
  · exact fun _ _ _ path _ _ _ lo hi _ h => emptyNoCommit hw sim cov empty path lo hi h
  exact fun _ _ ran _ path res answer _ back =>
    emptyResult hw sim cov iss entry st empty ran path res answer back

theorem dataContract (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (obs : Observed run k n) (first : FirstUser run k)
    (iss : ScalarIssue run k i j p false) (entry : AttemptEntry run i j u p)
    (st : SysRead.Stack sp) (pos : 0 < SysRead.amount (view (run u)) (row p)) :
    AttemptContract w e sig run k n i j u p false sp ret
      (DataReadCheck (i ≠ 0) w e sig b u (run u) i (row p) sp ret)
      (DataReadPost w e sig b (run u) i (row p) sp ret) := by
  constructor
  · exact fun _ _ _ _ h => dataCheck h
  · exact fun _ _ h => dataOutput h
  · exact fun _ _ limit path gap => readPrefix hw sim cov obs iss entry st limit path gap
  · exact fun _ _ _ path _ lo hi _ _ _ h => readSelectedOfCommit hw sim cov path lo hi h
  · exact fun _ _ _ _ res blocked => (dataNonblock pos res blocked).elim
  exact fun _ _ ran limit path res _ next back =>
    dataResult hw sim cov obs first iss entry st pos ran limit path res next back

end Kernel.Proofs.Direct.ProcessPipeCall
