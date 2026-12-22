import Kernel.Proofs.ProcessDescriptorsFrame
import Kernel.Proofs.RegistryPCChannels
import Kernel.Proofs.FsRunFileFields

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

variable {a : KernelArtifact} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c z : PlatformState} {k j : Nat} {s : TraceStates}

theorem Fixed.step_files (h : Fixed a s k) (seen : ∃ u ≤ k, (s u).cpu.CPL = 3)
    (files : Frame Registry.fileBytes (s k).cpu.external (s (k+1)).cpu.external) :
    Fixed a s (k+1) :=
  h.frame_after seen (FsRun.SameChannels.of_files files)

theorem Fixed.files_span {P : Check} (h : Fixed a (traceWith e sig b) k)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (state : traceWith e sig b k = c) (covered : CoveredPrefix e sig b k)
    (path : Span e sig P k c j z)
    (files : ∀ {l x y o}, P l x y o → Frame Registry.fileBytes x.cpu.external y.cpu.external) :
    Fixed a (traceWith e sig b) j := by
  have history := path.fold (fun l v =>
    CoveredPrefix e sig b l ∧ traceWith e sig b l = v ∧ k ≤ l ∧ Fixed a (traceWith e sig b) l)
    ⟨covered,state,Nat.le_refl _,h⟩ (by
      rintro l x y obs ⟨cov,same,le,old⟩ edge hit
      obtain ⟨next,atD,_⟩ := edge.actual same cov
      refine ⟨next,atD,Nat.le.step le,old.step_files ?_ ?_⟩
      · obtain ⟨u,hu,user⟩ := seen
        exact ⟨u,Nat.le_trans hu le,user⟩
      · rw [same,atD]
        exact files hit)
  exact history.2.2.2

theorem Fixed.framed {P : Check} (h : Fixed a (traceWith e sig b) k)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (state : traceWith e sig b k = c) (covered : CoveredPrefix e sig b k)
    (path : Span e sig (Registry.PC.protect P) k c j z)
    (frame : ∀ {l x y obs}, P l x y obs → Frame Registry.roleBytes x.cpu.external y.cpu.external ∧
      Frame Registry.fileBytes x.cpu.external y.cpu.external) :
    Fixed a (traceWith e sig b) j :=
  h.files_span seen state covered path fun hit => (frame hit.1).2

theorem Fixed.journal (h : Fixed a (traceWith e sig b) k)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (state : traceWith e sig b k = c) (covered : CoveredPrefix e sig b k)
    (path : Span e sig (Registry.PC.Journal.Step w e sig) k c j z) :
    Fixed a (traceWith e sig b) j :=
  h.framed seen state covered path fun hit => ⟨hit.roles,hit.files⟩

theorem Fixed.call {i : Fin 16} {n : Nat} {ip : Addr} (h : Fixed a (traceWith e sig b) k)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (req : SlotModel.SysTransition.IssuedCall w e sig b k i n ip) :
    Fixed a (traceWith e sig b) (k+1) :=
  h.step_files seen (req.call.frame.mono fun _ hp => Registry.loading_input (.inr (.inl hp)))

end Kernel.Proofs.Direct.ProcessDescriptors
