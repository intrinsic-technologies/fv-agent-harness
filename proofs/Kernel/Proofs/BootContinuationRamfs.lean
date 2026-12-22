import Kernel.Proofs.IngressRunSetup
import Kernel.Proofs.RegistryUser
import Kernel.Proofs.NicExecResponse
import Kernel.Proofs.RegistryBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {s : GrubBoot.State} {source tail : PlatformEnv}
  {start model b c : PlatformState} {sig : SignalSchedule} {i j k n : Nat}
  {m r : Ram}

structure BeforeRoles (w : InitialWorld) (model : PlatformState) (m : Ram) : Prop where
  loader : Registry.LoaderStart w model m
  memory : Registry.BootMemory m
  domain : restricted w m

theorem BeforeRoles.ramfs (hb : Booted pin w tail model)
    (exit : Paging.Exit w tail sig model k) (atB : ColdPhase.At w tail sig model i b)
    (ret : RunIngress.RamfsReturn tail sig model b k)
    (rows : Frame (fun p => Registry.freeBytes p ∨ Registry.fileBytes p)
      (traceWith tail sig model k).cpu.external b.cpu.external) :
    BeforeRoles w model b.cpu.external := by
  refine ⟨.after_paging hb exit atB rows,.cold hb exit atB ret.tables,?_⟩
  apply (boot_restricted hb).frame
  have frame := (Nmi.cold atB.actual).frame
  rw [atB.reached.actual] at frame
  exact frame.mono fun _ hp => .inr (.inr hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeRoles.frame (h : BeforeRoles w model m) (hw : valid w)
    (keep : Frame (Registry.nicFixed w) m r) : BeforeRoles w model r := by
  refine ⟨h.loader.nic_init hw keep,h.memory.nic_init hw keep,h.domain.frame (keep.mono ?_)⟩
  intro p hp
  have lo := (outside_bounds hw hp).1
  have dev := (outside_bounds hw hp).2.2.2.1
  refine ⟨⟨?_,fun hit => dev (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩,
    dev,?_,?_⟩
  · rw [InterruptFrame.inside]
    omega
  all_goals unfold Window; omega

structure Response (w : InitialWorld) (tail : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  read : NicExec.ReadSequence w tail b c
  kept : BeforeRoles w model c.cpu.external
  history : ∃ l d, Span tail sig (NicExec.Guarded w tail sig) i b l d ∧
    NicExec.BeforeBar w tail b d ∧ Span tail sig (NicBar.Checked w tail sig) l d j c

end Kernel.Proofs.Direct.BootPair
