import Kernel.Proofs.RunServiceRamfsWriteRxCheck
import Kernel.Proofs.SysTransitionWritePhysServiceFrame

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep0 phys0_kstack)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {w : InitialWorld} {i : Fin 16} {x : View} {s ret : Addr}

theorem fileCallsTameX0 (hw : valid w) (C : Prop)
    (src : DwordCompare.Write.Source w i s ret x) :
    StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileCallsTameP
      w C x i s ret := by
  have safe : Away w PhysKeep0 :=
    ⟨phys0_kstack,fun _ => PhysKeep0.not_meta,fun _ => PhysKeep0.not_pool⟩
  intro k reg
  obtain ⟨n,v,_,track⟩ :=
    StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Expanded.fileTracks
      hw safe C src k reg
  exact ⟨n,v,track⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
