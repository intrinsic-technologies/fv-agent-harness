import Kernel.Proofs.PrepQuiet
import Kernel.Proofs.PrepRamKeep
import Kernel.Proofs.PrepMemoryExit
import Kernel.Proofs.PrepPciBars

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 500000

structure Returned (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (original before : Ram) (t : GrubBoot.State) : Prop where
  ready : Ready w e l h original t
  ip : t.cpu.RIP = 0x200355
  rsp : t.cpu.GPR[4] = 0x1240000
  rax : t.cpu.GPR[0] = bump (w.payload 3).size
  pci : t.pci = PrepPci.commandState 6
  supported : h.Supported
  placed : PrepMemory.Placed w l e original t.cpu.external
  keep : Frame PrepRam.Keep before t.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {original before : Ram} {x : View} {s t : GrubBoot.State}

theorem Passed.returned (post : Passed w e l h original s t)
    (input : l.Valid w e before) (out : PrepMemory.Output w l e original x)
    (image : Frame PrepRam.Keep before x.ram)
    (kept : PrepPci.Kept 0x123fef0 x.ram s.cpu.external)
    (pci : s.pci = PrepPci.commandState 6) (supported : h.Supported) :
    Returned w e l h original before t := by
  have frame := PrepRam.return_frame kept post.frame
  exact ⟨post.ready,post.ip,post.rsp,post.rax,post.pci.trans pci,supported,
    out.placed.frame (frame.mono fun _ hp => hp.zone input),
    PrepRam.return_keep image kept post.frame⟩

theorem after_pci (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (input : l.Valid w e before) (out : PrepMemory.Output w l e original x)
    (image : Frame PrepRam.Keep before x.ram)
    (ready : Ready w e l h original s) (sp : s.cpu.GPR[4] = 0x123fef0)
    (kept : PrepPci.Kept 0x123fef0 x.ram s.cpu.external)
    (path : (s.cpu.RIP = 0x20aad8 ∧ s.cpu.GPR[0] = bump (w.payload 3).size ∧
        s.pci = PrepPci.commandState 6 ∧ h.Supported) ∨
      (s.cpu.RIP = 0x20ae4e ∧ PrepPlan.Reset s ∧ ¬ h.Supported)) :
    PrepJoin.Stage e h (PrepPlan.Safe w l original) s (fun t =>
      Returned w e l h original before t ∨ (PrepPlan.Outcome w e l h original t ∧ ¬ h.Supported)) := by
  have fetch := kept.ret.trans out.ret
  rcases path with ⟨ip,rax,pci,supported⟩ | ⟨ip,reset,unsupported⟩
  · exact (resume hw he ready ip sp rax fetch).weaken fun post =>
      .inl (post.returned input out image kept pci supported)
  · exact (halt hw he ready ip sp fetch reset unsupported).weaken fun post => .inr post

end Kernel.Proofs.Direct.PrepQuiet
