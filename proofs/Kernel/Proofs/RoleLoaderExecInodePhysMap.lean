import Kernel.Proofs.RoleLoaderExecInodePhys
import Kernel.Proofs.FamilyVmMapLoggedPhys

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions UserMap
set_option autoImplicit false

theorem mapPhys_fit (i : Fin 16) : KFit i SlotModel.HighCert.physKeep := by
  refine ⟨fun p hk hs => ?_,fun p hp hk => ?_,fun p hk => SlotModel.HighCert.physKeep_nmi hk⟩
  · have := SlotModel.HighCert.physKeep_tight hk
    unfold SlotModel.StackCopy.KStack at hs
    omega
  · have := Nat.le_trans (c6iMetalLayout_slotBounds i).1 hp.1
    have := SlotModel.HighCert.physKeep_tight hk
    omega

theorem mapPhys_route {w : InitialWorld} {D : Addr → Prop} (hw : valid w) (i : Fin 16) :
    MapRoute w i D SlotModel.HighCert.physKeep :=
  fun c log => SlotModel.HighCert.FTrackL.mapPagePhys hw c log

end Kernel.Proofs.Direct.ProcRecovery.Load

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 16} {src info : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem inodeLoadPhys (sel : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (h : ProcRecovery.Load.Caller i 0x123fe40 src info (view b))
    (rs : ∀ y : View, y.ram = b.cpu.external → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad b.cpu.external (src+4) 32 = BitVec.ofNat 32 n)
    (kind : elfSrcKind b.cpu.external src ≠ 0)
    (size : elfSrcSize b.cpu.external src = KernelObjects.Ramfs.inoSize b.cpu.external n ∨
      KernelObjects.Ramfs.inoSize b.cpu.external n = 0) :
    Resume.PlanCost e sig (Assembly.Slice.SlotTameK i SlotModel.HighCert.physKeep w e sig)
      (inodeLoadCostAfterValidation i (view b) n src info) k b
      (fun _ c => HighCert.KernelResult (fun _ => False) w e b (InodeLoadPost i info (view b)) c) :=
  inodeLoadTameP (ProcRecovery.Load.mapPhys_fit i)
    (ProcRecovery.Load.mapPhys_route sel.ready.world i) sel he dma h rs ino kind size

end Kernel.Proofs.Direct.SlotModel.Selected
