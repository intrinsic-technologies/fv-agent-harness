import Kernel.Proofs.NicAdminMacPhysRead
import Kernel.Proofs.RunServiceRamfsWrite

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {s ret : Addr} {x : View}

theorem physAway (w : InitialWorld) : RamfsWrite.Away w SysTransition.PhysKeep :=
  ⟨SysTransition.phys_kstack,fun _ lo hi => SysTransition.PhysKeep.not_meta lo hi,
    fun _ log => SysTransition.PhysKeep.not_pool log⟩

theorem fileCallsPhys (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x) :
    SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileCallsTameP
      w C x i s ret := by
  have _ := Ci
  intro k reg
  obtain ⟨n,v,_,run⟩ := RamfsWrite.fileTracks hw (physAway w) C src k reg
  exact ⟨n,v,run⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
