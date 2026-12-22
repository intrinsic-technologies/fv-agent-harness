import Kernel.Proofs.RunServiceRamfsWriteAllocRxCheck
import Kernel.Proofs.NicAdminMacPhysRead
import Kernel.Proofs.NicAdminMacTrapRxCheck

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep phys_kstack)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

tamex_read SlotModel.RamfsWrite.Expanded.fileTracks

variable {w : InitialWorld} {i : Fin 16} {x : View} {s ret : Addr}

theorem physAway (w : InitialWorld) : Away w PhysKeep :=
  ⟨phys_kstack,fun _ => PhysKeep.not_meta,fun _ => PhysKeep.not_pool⟩

theorem fileTracksX (hw : valid w) (C : Prop) (src : DwordCompare.Write.Source w i s ret x)
    (k : Fin 128) (reg : DwordCompare.Write.Regular x i k) :
    ∃ n v, 0 < n ∧ ∀ y, DwordCompare.Write.FileEntry x i s ret k y →
      HighCert.ATrackX w C PhysKeep (fun _ => False) (HighCopy.PoolLog w) n y
        (ColdGuardWrite.Exit w y (s-64) (DwordCompare.Write.fileIndex x k) v) :=
  StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.Expanded.fileTracks
    hw (physAway w) C src k reg

theorem fileCallsTameX (hw : valid w) (C : Prop)
    (src : DwordCompare.Write.Source w i s ret x) :
    ∀ k, DwordCompare.Write.Regular x i k → ∃ n v, ∀ y,
      DwordCompare.Write.FileEntry x i s ret k y →
      HighCert.ATrackX w C PhysKeep (fun _ => False) (HighCopy.PoolLog w) n y
        (ColdGuardWrite.Exit w y (s-64) (DwordCompare.Write.fileIndex x k) v) := by
  intro k reg
  obtain ⟨n,v,_,track⟩ := fileTracksX hw C src k reg
  exact ⟨n,v,track⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
