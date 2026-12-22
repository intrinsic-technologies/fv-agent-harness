import Kernel.Proofs.RegistryRun
import Kernel.Proofs.LoaderSpanRelocate
import Kernel.Proofs.RegistryEmpty

namespace Kernel.Proofs.Registry

open X86.Machine X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct Direct.RunSecurity Direct.ProcessRun
set_option autoImplicit false

structure ChannelFrame (s : TraceStates) (k : Nat) : Prop where
  fd : ∀ (i : Fin 16) (d : Fin 32),
    ramReadU32 (s (k+1)).cpu.external (Transport.fdAddr lm i d) =
    ramReadU32 (s k).cpu.external (Transport.fdAddr lm i d)
  refs : ∀ j : Fin 128,
    ramReadU32 (s (k+1)).cpu.external (Transport.openFileAddr lm j.val) =
    ramReadU32 (s k).cpu.external (Transport.openFileAddr lm j.val)
  kind : ∀ j : Fin 128,
    ramReadU32 (s (k+1)).cpu.external (Transport.openFileAddr lm j.val + 4) =
    ramReadU32 (s k).cpu.external (Transport.openFileAddr lm j.val + 4)
  obj : ∀ j : Fin 128,
    ramReadU32 (s (k+1)).cpu.external (Transport.openFileAddr lm j.val + 8) =
    ramReadU32 (s k).cpu.external (Transport.openFileAddr lm j.val + 8)
  pipe : ∀ p : Fin 4,
    ramReadU32 (s (k+1)).cpu.external (Transport.pipeAddr lm p.val) =
    ramReadU32 (s k).cpu.external (Transport.pipeAddr lm p.val)
  live : ∀ i, Transport.live lm (s (k+1)) i → Transport.live lm (s k) i
  original : ∀ i, Transport.original lm s k i → Transport.original lm s (k+1) i

variable {s : TraceStates} {k : Nat} {I : Invariant} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b c d z : PlatformState} {t : BusCpu} {i : Fin 16} {o r : StepObs}

theorem ChannelFrame.of_frames (files : Frame fileBytes (s k).cpu.external (s (k+1)).cpu.external)
    (roles : Frame roleBytes (s k).cpu.external (s (k+1)).cpu.external) :
    ChannelFrame s k := by
  have state (j : Fin 16) : FieldEq (s k) (s (k+1)) j lm.procStateOff :=
    role_eq roles j (by decide) (by decide)
  constructor
  · exact fun j d => LoaderSpan.word32 files _ (fd_inside j d).byte
  · intro j
    exact LoaderSpan.word32 files _ (fun u hu => (ofile_inside j).byte u (by omega))
  · intro j
    exact LoaderSpan.word32 files _ ((ofile_inside j).sub 4 4 (by decide)).byte
  · intro j
    exact LoaderSpan.word32 files _ ((ofile_inside j).sub 8 4 (by decide)).byte
  · intro p
    have area := pipe_inside ⟨p.val,by omega⟩
    exact LoaderSpan.word32 files _ (fun u hu => area.byte u (by omega))
  · exact fun j => live_before (state j)
  · intro j prev
    apply extend_boot prev
    · have old : Transport.live lm (s k) j := by
        obtain ⟨_,_,le,_,history⟩ := prev
        exact (history k le (Nat.le_refl _)).1
      have eq := state j
      unfold FieldEq field at eq
      unfold Transport.live
      rw [eq]
      exact old
    · exact same_fields fun _ lo hi => role_eq roles j (by omega) hi

theorem ChannelFrame.of_tables (f : AgreeOn tables (s k).cpu.external (s (k+1)).cpu.external) :
    ChannelFrame s k :=
  .of_frames (file_frame (fd_fields (f.of_subset fd_support))) (roles_of_tables f)

end Kernel.Proofs.Registry
