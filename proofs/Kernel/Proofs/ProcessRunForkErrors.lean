import Kernel.Proofs.ProcessRunCandidate
import Kernel.Proofs.ProcessRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell)
open Direct.Schedule (SaveCheck)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
  {b c d : PlatformState} {p : Fin 16} {m : Ram} {x : View} {v : Addr}

theorem fork_low_reads (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (path : Span e sig (KernelChecked w e sig) k b l c)
    (tables : Frame BootPT.area b.cpu.external c.cpu.external) (t : Fin 16) :
    Frame (UserState.Reads t) b.cpu.external c.cpu.external := by
  have steps : Span e sig (SaveCheck w e sig t) k b l c :=
    path.map fun _ _ _ _ _ step => .inl step
  have desc := steps.fold (fun _ z => UserRun.TableFrame b z) (Frame.refl _)
    fun _ _ _ _ old _ step => old.trans step.descriptors
  have high := steps.fold (fun _ z => Frame (c6iMetalLayout.slotRange t).contains b.cpu.external z.cpu.external)
    (Frame.refl _) fun _ _ _ _ old _ step => old.trans (save_slot he hw step t)
  rintro q (user | page | tab)
  · exact high q user
  · exact tables q page.1
  · exact desc.fields q tab

end Kernel.Proofs.Direct.SlotModel.ProcessRun
