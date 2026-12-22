import Kernel.Proofs.NicAdminMacHorizon
import Kernel.Proofs.RegistryPCMacRequest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open Assembly.Slice (Program Request Launch ReturnedAt callerPC)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {n : Nat}

theorem BootEvidence.record (boot : BootEvidence w e sig b) (hb : Booted pin w e b)
    (hist : MacLog.At w e sig b n) : Record w e sig b n ∨ Rest w e sig b n := by
  rcases boot.atTick hb n with log | ⟨i,le,first⟩
  · exact .inl (.checked hb.1 hist log)
  by_cases code : Program (traceWith e sig b i)
  · have start := (Assembly.Slice.adminStartup hb (RunGuardCold.adminPath hb sig)).toPrefix
    rcases Registry.Wipe.selectedRecords hb start first (boot.continuing first)
        (boot.history hb first.2) code le with steps | endAt
    · exact .inl (steps n le (Nat.le_refl _))
    · exact .inr ⟨i,le,first,.inr endAt⟩
  exact .inr ⟨i,le,first,.inl code⟩

open MacLog in
theorem Remaining.ofBoot (tail : Remaining)
    (logged : ∀ {w e b}, Booted pin w e b → ∀ sig, BootEvidence w e sig b) :
    Kernel.Proofs.Checked.selectedMacAdoption := by
  refine ⟨selectedImage,MacLog.layout.1,MacLog.layout.2.1,MacLog.layout.2.2,?_⟩
  intro w e b hb
  refine ⟨initial_mac hb,?_⟩
  intro sig n cov
  have step {k : Nat} (cover : CoveredPrefix e sig b (k+1)) (old : MacLog.At w e sig b k) :
      Record w e sig b k :=
    ((logged hb sig).record hb old).elim id (fun rest => tail.step hb cover rest old)
  have history : MacLog.At w e sig b n := by
    induction n with
    | zero => exact .init hb
    | succ k ih => exact (step cov (ih (cov.mono (Nat.le_succ _)))).after
  have ready (active : MacLog.Active e sig b n) : Complete w (stores e sig b) n := by
    rcases active with now | ⟨more,used⟩
    · exact history.active now
    · exact (step more history).guard used
  refine ⟨history.config,fun more => (step more history).protect,?_,
    fun active => history.complete (ready active)⟩
  intro ix
  refine ⟨?_,fun more _ mem => (step more history).write.eligible (i := ix) mem,
    fun active => ready active ix⟩
  rcases history.cell ix with zero | ⟨seen,read,_⟩
  · exact .inl zero
  · exact .inr ⟨seen,read⟩

theorem Remaining.adoption (tail : Remaining) (journals : CommandJournal) :
    Kernel.Proofs.Checked.selectedMacAdoption :=
  tail.ofBoot (fun hb sig => journals.boot hb sig)

end Kernel.Proofs.Direct.NicAdmin.Mac
