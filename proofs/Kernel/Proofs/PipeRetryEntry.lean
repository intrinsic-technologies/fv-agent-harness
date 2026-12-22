import Kernel.Proofs.PipeRetryHistory
import Kernel.Proofs.ProcessPipeCallArgs
import Kernel.Proofs.ProcessPipeCallBoundary
import Kernel.Proofs.ProcessSwitchAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret ip : Addr}
  {idle flag : Bool} {first n d t j k : Nat} {p : Rings.Pipe} {wr : Bool}

theorem physicalArguments
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (jd : j < d)
    (saved : SavedIssue w e sig b j (roundSlot first n) ip
      (regRax (traceWith e sig b j).cpu) 2 x) :
    let i := roundSlot first n
    let s := traceWith e sig b
    Call pin s i j ∧ (procWord i x.cpu.external 14).toNat = nr s j ∧
      Arguments s j (view a) ∧ pid s t i = pid s j i := by
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  have elapsed := h.elapsed
  have entry := sim.state (cov.mono (show j ≤ t by omega))
  rw [entry] at saved
  obtain ⟨call,num,args,identity,_⟩ := retryArguments saved h
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold Call Transport.entered
    rw [entry,sim.state (cov.mono (show j + 1 ≤ t by omega))]
    exact call
  · rw [nr,entry,num]
  · constructor <;> rw [entry]
    · exact args.fd
    · exact args.ptr
    · exact args.len
  · unfold pid
    rw [sim.state cov,entry]
    exact identity

theorem retryEntry
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (jd : j < d) (args : Arguments (traceWith e sig b) j (view a))
    (reads : Frame (UserState.Reads (roundSlot first n))
      (traceWith e sig b j).cpu.external x.cpu.external)
    (boot : Transport.bootPipe link (traceWith e sig b) t p.val)
    (identity : pid (traceWith e sig b) t (roundSlot first n) =
      pid (traceWith e sig b) j (roundSlot first n)) :
    AttemptEntry (traceWith e sig b) (roundSlot first n) j t p := by
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have eq := (sim.state (sim.covered.mpr h.facts.covered)).trans h.facts.actual
  refine ⟨by have := h.elapsed; omega,?_,?_,boot,identity⟩
  · rw [eq]
    exact args
  rw [eq]
  exact reads.trans (retryDispatchReads h _)

end Kernel.Proofs.Direct.PipeRetry
