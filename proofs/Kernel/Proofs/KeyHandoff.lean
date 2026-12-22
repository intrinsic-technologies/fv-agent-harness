import Kernel.Proofs.KeyHandoffAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {I : Invariant}

theorem startupPageConfinement (run : InductiveRun I) (boot : Startup) (law : Local I) :
    Kernel.Proofs.Checked.selectedStartupPageConfinement := by
  refine ⟨selectedImage,?_⟩
  intro w e b hb sig n cov
  have now := RunSecurity.atTrace run hb cov
  have since := law.since run boot hb cov
  refine ⟨fun user => law.mapped now (since ⟨n,Nat.le_refl _,user⟩) user,?_,?_⟩
  · intro seen
    have past := since seen
    exact ⟨past.stage,law.gap run now past,fun next => (law.guarded run now past next).step⟩
  · intro first
    have launch := boot.entry hb first
    obtain ⟨online,_,_,done⟩ := launch.returned
    exact ⟨launch.journals.onTrace,done.launch.zero.2,done.launch.mapped,done.launch.confined,
      online,done.status,done.pages.page⟩

theorem assembly (run : InductiveRun Assembly.ExecutionInvariant) (boot : Startup)
    (rest : RemainingAttempts) (inside : Interior) : Kernel.Proofs.Checked.selectedStartupPageConfinement :=
  startupPageConfinement run boot (.assembly rest inside)

end Kernel.Proofs.Direct.KeyHandoff
