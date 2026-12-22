import Kernel.Proofs.ProcessPipeCallEntry
import Kernel.Proofs.ProcessPipeCallReadSuccess
import Kernel.Proofs.ProcessPipeCallReadReceiptPlan
import Kernel.Proofs.ProcessPipeCallNoChange
import Kernel.Proofs.ProcessPipeCallKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {b a c : PlatformState} {k j u r t l n : Nat} {p q : Rings.Pipe}
  {i : Slot} {sp ret : Addr} {wr : Bool} {xs : List UInt8}
local notation "run" => traceWith e sig b

theorem emptyNoCommit (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (empty : readSize (view a) i (row p) = 0)
    (path : Span e sig (EmptyReadCheck C w e sig a i (row p)) u (run u) r c)
    (lo : u ≤ t) (hi : t < r) (hit : Commit run k t q wr xs) : False :=
  commitChanged hit (emptyCount hw sim cov empty path lo hi)

theorem emptyResult (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (iss : ScalarIssue run k i j p false)
    (entry : AttemptEntry run i j u p) (st : SysRead.Stack sp)
    (empty : readSize (view (run u)) i (row p) = 0) (ran : u < r)
    (path : Span e sig (EmptyReadCheck C w e sig (run u) i (row p)) u (run u) r (run r))
    (res : EmptyReadPost w e (run u) i (row p) sp ret r (run r))
    (answer : (run r).cpu.GPR[0] ≠ kBlock) (back : AttemptReturn run i r l) :
    AttemptResult run k i j u r l p false := by
  have done := back.done
  obtain ⟨stop,same⟩ := emptyReadExit (p := p) hw entry.before (by omega : u < l)
    entry.args iss.tree entry.pre st res.1 back.post back.retained empty
  rcases stop with blocked | error
  · exact (answer (back.retained.symm.trans blocked)).elim
  exact .inr ⟨error,same,fun _ lo hi _ => emptyNoCommit hw sim cov empty path lo hi⟩

theorem dataNonblock (pos : 0 < SysRead.amount (view a) (row p))
    (res : DataReadPost w e sig b a i (row p) sp ret r c) : c.cpu.GPR[0] ≠ kBlock := by
  obtain ⟨y,cur,_,piped,_⟩ := res
  intro bad
  have small : NotPositive (view c).regs[0] := by
    change NotPositive c.cpu.GPR[0]
    rw [bad]
    exact .inr (by decide)
  rw [cur.atStore.same.regs,piped.back.result] at small
  exact small.reject pos (SysRead.amount_le _ _)

theorem dataResult (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (obs : Observed run k n) (first : FirstUser run k)
    (iss : ScalarIssue run k i j p false) (entry : AttemptEntry run i j u p)
    (st : SysRead.Stack sp) (pos : 0 < SysRead.amount (view (run u)) (row p))
    (ran : u < r) (limit : l ≤ k+n)
    (path : Span e sig (DataReadCheck C w e sig b u (run u) i (row p) sp ret) u (run u) r (run r))
    (res : DataReadPost w e sig b (run u) i (row p) sp ret r (run r))
    (next : Next run i j l) (back : AttemptReturn run i r l) :
    AttemptResult run k i j u r l p false := by
  obtain ⟨y,cur,out,piped,bytes⟩ := res
  have kept := ReadPhase.keeps hw sim cov path
  have live := liveAt first (kept.boot (p := p) entry.boot (by omega))
  refine .inl (readResult hw obs live iss.start entry.before (by omega) back.done limit
    iss.call iss.endpoint iss.number iss.role next ?_ st entry.args iss.tree entry.pre back.post
    path ?_ cur out piped pos bytes back.retained)
  · intro t lo hi
    exact (keepPid (kept.frame lo (by omega))).trans entry.identity
  intro t lo hi change
  exact ⟨_,ReadPhase.progress hw sim cov path lo hi change⟩

end Kernel.Proofs.Direct.ProcessPipeCall
