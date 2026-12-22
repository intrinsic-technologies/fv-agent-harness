import Kernel.Proofs.RunServiceOrdinary
import Kernel.Proofs.SlotModelHistoryPlan
import Kernel.Proofs.HighCertSelected
import Kernel.Proofs.FamilyPathsResolveRxCheck
import Kernel.Proofs.FamilyFilesResolveEnd

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l n : Nat} {a c : PlatformState} {i : Fin 16} {x : View} {Q : View → Prop}

namespace SysTransition.History
open Kernel.Proofs.Direct.ProcessRun

theorem Step.dmaBacked (path : Span e sig (Step w e sig) k a l c)
    (back : FlowCert.DmaBacked a.cpu.external) : FlowCert.DmaBacked c.cpu.external :=
  path.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) back
    fun _ _ _ _ prev edge hit => RunService.replay_aperture edge hit.request.kernel.replays prev

end SysTransition.History

namespace HighCert
variable {D K : Addr → Prop} {J : Addr → UInt8 → Prop} {C : Prop}

theorem KernelResult.selectedCopy (out : KernelResult D w e a Q c)
    (path : Span e sig (SysTransition.WithRx (NanoTime.Sys.WithControl
      (KernelCode.Checked D J w e sig (TameCheck C K w e sig)))) k a l c)
    (sel : SlotModel.Selected w e i a)
    (start : Frame (Resume.StableByte w) x.ram a.cpu.external)
    (frame : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    SlotModel.Selected w e i c := by
  have checked := path.map (Q := KernelSecure D J w e sig) fun _ _ _ _ _ hit =>
    ⟨hit.1.1.1,hit.1.1.2.1.1.1⟩
  obtain ⟨ready,state,keep,data,y,post,_,last⟩ := out
  apply KernelSecure.selected checked sel ready.toReady state keep data
  apply ready.toReady.image sel.image
  intro p hp
  have stable := Direct.Inputs.stable sel.ready.world (Direct.Inputs.tables hp)
  exact (last p stable).trans ((frame y post p hp).trans (start p stable).symm)

end HighCert

namespace FsRun.Resolve
variable {s ret : Addr}

theorem CallResult.selectedReady (out : CallResult w e sig k a s ret l c)
    (sel : SlotModel.Selected w e i a) (hm : restricted w a.cpu.external)
    (back : FlowCert.DmaBacked a.cpu.external)
    (frame : ∀ y, Post (view a) s ret y → Frame BootPT.area a.cpu.external y.ram) :
    SlotModel.Selected w e i c ∧ HighCert.Ready w e c := by
  have done := FamilyFiles.resolveSegEnd a sel.ready.world hm out
  obtain ⟨y,post,mt⟩ := out.result
  have tables : Frame BootPT.area a.cpu.external c.cpu.external :=
    (frame y post).trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
  have image := out.ready.image sel.image tables
  exact ⟨⟨out.ready,out.kernel,sel.system.transfer out.kept.regs,image,
    out.kept.root.trans sel.root,done.memory sel.memory,by rw [out.data.debugctl]; exact sel.off⟩,
    .ofImage out.ready image fun p hp => done.backing p (back p hp)⟩

end FsRun.Resolve

end Kernel.Proofs.Direct.SlotModel
