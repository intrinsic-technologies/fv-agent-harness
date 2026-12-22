import Kernel.Proofs.ProcessPipeCallEntry
import Kernel.Proofs.ProcessPipeCallKeep
import Kernel.Proofs.ProcessPipeCallNoChange
import Kernel.Proofs.ProcessPipeCallWriteReceiptPlan
import Kernel.Proofs.ProcessPipeCallWriteSuccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.Direct.SlotModel.SysTransition (WriteVisit ReceiptPost)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {b : PlatformState}
  {s : TraceStates} {k j u r l n : Nat} {p : Rings.Pipe} {i : Slot} {wr : Bool} {sp ret : Addr}

local notation "run" => traceWith e sig b

theorem writeResult (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (obs : Observed run k n) (first : FirstUser run k)
    (before : j < u) (ran : u < r) (done : r ≤ l) (limit : l ≤ k+n)
    (call : Call pin run i j) (ep : Endpoint run i j p true) (number : nr run j = scalar true)
    (role : i = owner p true) (next : Next run i j l)
    (boot : Transport.bootPipe link run u p.val) (id : pid run u i = pid run j i)
    (src : Write.Source w i sp ret (view (run u))) (args : Arguments run j (view (run u)))
    (tree : UserState.Tree (run j).cpu.external i) (back : UserRun.SlotBacked (run j).cpu.external i)
    (pre : Frame (UserState.Reads i) (run j).cpu.external (run u).cpu.external)
    (path : Span e sig (WriteVisit C w e sig (view (run u)) i sp ret) u (run u) r (run r))
    (res : HighCert.TrapResult (fun _ => False) w e (run u)
      (ReceiptPost (view (run u)) i (row p) sp ret) (run r))
    (answer : (run r).cpu.GPR[0] ≠ kBlock)
    (post : Frame (UserState.Reads i) (run r).cpu.external (run l).cpu.external)
    (retained : (run l).cpu.GPR[0] = (run r).cpu.GPR[0]) :
    Bounded (run j).cpu.GPR[2] (run l).cpu.GPR[0] ∧ AttemptResult run k i j u r l p true := by
  obtain ⟨same,bound,out⟩ := writeExit (p := p) hw before (by omega : u < l)
    args tree pre src res post retained
  refine ⟨bound,?_⟩
  rcases out with blocked | stop | ⟨pos,sent⟩
  · exact (answer (retained.symm.trans blocked)).elim
  · have small := noPositive (.inr stop)
    rw [retained] at small
    have none := noWriteCount (p := p) src.toInput res small
    have once := WriteVisit.once (p := p) hw sim cov path src.toInput
    exact .inr ⟨stop,same,fun _ lo hi _ event => once.noCommit none lo hi event⟩
  have kept := WriteVisit.keeps hw sim cov path
  have live := liveAt first (kept.boot (p := p) boot (by omega))
  have start : k ≤ j := Nat.le_of_not_gt fun lt => first.2 j lt next.start.1
  refine .inl (writeSuccess obs live start before (by omega) done limit call ep number role next
    ?_ src.toInput args tree back pre ?_ sent pos retained same)
  · intro t lo hi
    exact (keepPid (kept.frame lo (by omega))).trans id
  intro t lo hi change
  exact ⟨_,_,WriteVisit.progress hw sim cov path lo hi change⟩

end Kernel.Proofs.Direct.ProcessPipeCall
