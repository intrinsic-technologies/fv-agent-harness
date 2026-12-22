import Kernel.Proofs.PipeRetryReach
import Kernel.Proofs.PipeRetryEntry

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
set_option maxHeartbeats 550000

theorem localOrigin {w e sig b u ret idle first n flag d x t a}
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (sleep : Sleepers w e sig b d x)
    (small : (procWord (roundSlot first n) x.cpu.external 14).toNat < 4) :
    let i := roundSlot first n
    let s := traceWith e sig b
    ∃ j ip, j < d ∧ Away s i j t ∧
      SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x ∧
      (nr s j < 2 → Frame (UserState.Reads i) (s j).cpu.external x.cpu.external) := by
  obtain ⟨j,ip,old⟩ := sleep _ ⟨h.entry.blocked,small⟩
  have jd := old.before
  have dt := h.elapsed
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cov := sim.covered.mpr h.facts.covered
  have pre := cov.mono (show j ≤ t by omega)
  refine ⟨j,ip,jd,?_,?_,?_⟩
  · intro z jz zt user
    unfold User at user
    rw [sim.state (cov.mono (Nat.le_of_lt zt))] at user
    rcases Nat.lt_or_ge z d with zd | dz
    · exact old.away z jz zd user
    have edge := (h.dispatch.traced h.entry.facts.actual h.entry.facts.covered).2.2 z dz zt
    exact absurd (edge.1.1.1.priv.1.symm.trans user.1) (by decide)
  · rw [sim.state pre]
    exact old.saved
  unfold nr
  rw [sim.state pre]
  exact fun num => old.reads (Nat.ne_of_lt num)

theorem sleepingVector (bound : BlockedEndpoint) : SleepingVector := by
  intro w e sig b k u ret idle first n flag d x t a wr h sleep
  dsimp only
  intro start number
  have small : scalar wr + 2 < 4 := by cases wr <;> decide
  obtain ⟨j,ip,jd,away,saved,_⟩ := localOrigin h sleep (by omega)
  obtain ⟨call,num,args,identity⟩ := physicalArguments h jd saved
  refine ⟨j,Nat.le_of_not_lt fun lt => start.2 j lt call.1,jd,call,
    num.symm.trans number,away,args,identity,?_⟩
  intro p choice boot
  have fd : a.cpu.GPR[6] = (traceWith e sig b j).cpu.GPR[7] := args.fd
  rw [fd] at choice
  exact (bound h jd away (by omega) saved p wr).mpr ⟨choice,boot⟩

end Kernel.Proofs.Direct.PipeRetry
