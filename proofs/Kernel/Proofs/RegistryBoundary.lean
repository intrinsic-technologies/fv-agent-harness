import Kernel.Proofs.RegistryEntry
import Kernel.Proofs.RunColdRetention
import Kernel.Proofs.LoaderBoundaryBoot
import Kernel.Proofs.LoaderBoundarySlot
import Kernel.Proofs.LoaderBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure LoaderStart (w : InitialWorld) (b : PlatformState) (m : Ram) : Prop
    extends LoaderInputs w m where
  area : Frame RoleLoader.Area b.cpu.external m

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {m n : Ram} {k j : Nat} {r : Regs}

theorem cold_controls (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b k c) :
    Frame layoutControls b.cpu.external c.cpu.external := by
  apply (RunCold.retained hb atC.path).mono
  intro p hp
  have := layout_control_bounds hp
  unfold RunMac.LocalStore Workspace
  rw [InterruptFrame.inside]
  omega

theorem LoaderStart.cold (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b k c)
    (free : FreeSlots c.cpu.external) (files : EmptyFiles c.cpu.external) :
    LoaderStart w b c.cpu.external := by
  have f := cold_controls hb atC
  have ctl := (RoleLoader.boot_counters hb).frame (f.mono fun _ => Or.inr)
  have layout := (UserMap.LayoutWords.boot hb).frame (f.mono fun _ => Or.inl)
  exact ⟨⟨RunCold.image hb atC,⟨files,free,fun i hi => (Nat.not_lt_zero i.val hi).elim,
    ctl.next⟩,layout,ctl⟩,RunCold.roles hb atC⟩

theorem LoaderStart.after_paging (hb : Booted pin w e b) (exit : Paging.Exit w e sig b j)
    (atC : ColdPhase.At w e sig b k c)
    (keep : Frame (fun p => freeBytes p ∨ fileBytes p) (traceWith e sig b j).cpu.external
      c.cpu.external) : LoaderStart w b c.cpu.external :=
  .cold hb atC ((free_at_paging hb exit).frame (keep.mono fun _ => Or.inl))
    ((files_at_paging hb exit).frame (keep.mono fun _ => Or.inr))

omit [Kernel.Proofs.NetworkConfig] in
theorem LoaderStart.frame (h : LoaderStart w b m) (keep : Frame loaderBytes m n) :
    LoaderStart w b n :=
  ⟨h.toLoaderInputs.frame keep,h.area.trans (keep.mono fun _ => Or.inl)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem LoaderStart.nic_init (h : LoaderStart w b m) (hw : valid w) (keep : Frame (nicFixed w) m n) :
    LoaderStart w b n :=
  h.frame (keep.mono fun _ => loader_fixed hw)

theorem LoaderStart.present (h : LoaderStart w b m) (hb : Booted pin w e b) (old : Present m) :
    LoaderBoundary.Present m := by
  rintro p (direct | area)
  · exact old p direct
  · rw [h.area p area]
    exact LoaderBoundary.area_present hb area

end Kernel.Proofs.Registry
