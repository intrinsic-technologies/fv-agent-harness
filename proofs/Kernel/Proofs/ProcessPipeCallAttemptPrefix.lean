import Kernel.Proofs.ProcessPipeCallEntry
import Kernel.Proofs.ProcessPipeCallKeep
import Kernel.Proofs.ProcessPipeCallJournalRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {b : PlatformState}
  {k j u r n : Nat} {p : Rings.Pipe} {i : Slot} {sp ret : Addr}
local notation "run" => traceWith e sig b

theorem writePrefix (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (obs : Observed run k n)
    (iss : ScalarIssue run k i j p true) (entry : AttemptEntry run i j u p)
    (src : Write.Input i sp ret (view (run u))) (limit : r ≤ k+n)
    (path : Span e sig (WriteVisit C w e sig (view (run u)) i sp ret) u (run u) r (run r))
    (gap : Away run i j r) : AttemptPrefix run k i j u r p true := by
  refine ⟨?_,fun _ a b _ c d _ _ => (WriteVisit.once hw sim cov path src).once a b c d⟩
  intro t lo hi v xs hit
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hit.1
  have ch := (changed hit.2).1
  rw [Nat.add_sub_cancel_left] at ch
  have progress := WriteVisit.progress hw sim cov path lo hi (commitChanged hit)
  have id := (keepPid (i := i) ((WriteVisit.keeps hw sim cov path).frame lo (by omega))).trans entry.identity
  have lt := entry.before
  obtain ⟨_,dir,_,origin⟩ := progress.origin src entry.args.len entry.args.ptr iss.tree iss.backing
    entry.pre ((obs.ticks d (by omega)).tick p ch) (obs.inv d (by omega) p)
    (obs.journal d (by omega)) hit iss.start (by omega) iss.call iss.endpoint iss.number
    (fun z jz zt => gap z jz (by omega)) id
  exact ⟨dir,origin⟩

theorem readPrefix (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (obs : Observed run k n)
    (iss : ScalarIssue run k i j p false) (entry : AttemptEntry run i j u p)
    (st : SysRead.Stack sp) (limit : r ≤ k+n)
    (path : Span e sig (ReadPhase C (NonRow PhysKeep) w e sig b (run u) i (row p) sp ret u
      (view (run u))) u (run u) r (run r))
    (gap : Away run i j r) : AttemptPrefix run k i j u r p false := by
  refine ⟨?_,fun _ a b _ c d _ _ => (ReadPhase.once hw sim cov path st).once a b c d⟩
  intro t lo hi v xs hit
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hit.1
  have ch := (changed hit.2).1
  rw [Nat.add_sub_cancel_left] at ch
  have progress := ReadPhase.progress hw sim cov path lo hi (commitChanged hit)
  have id := (keepPid (i := i) ((ReadPhase.keeps hw sim cov path).frame lo (by omega))).trans entry.identity
  obtain ⟨dir,_,origin⟩ := progress.origin st entry.args iss.tree entry.pre
    ((obs.ticks d (by omega)).tick p ch) (obs.inv (d+1) (by omega) p)
    (obs.journal d (by omega)) hit iss.start entry.before iss.call iss.endpoint iss.number
    (fun z jz zt => gap z jz (by omega)) id
  exact ⟨dir,origin⟩

end Kernel.Proofs.Direct.ProcessPipeCall
