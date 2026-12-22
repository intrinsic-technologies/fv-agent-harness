import Kernel.Proofs.NicAdminGetcwdSubBody
import Kernel.Proofs.NicAdminGetcwdSetup

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem parentNat (c : BitVec 32) (small : c.toNat < 256) :
    (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8 : Addr).toNat = 8296 * c.toNat + 0x222af8 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  simp only [BitVec.reduceToNat]
  omega

theorem parentIno (m : Ram) (c : BitVec 32) (small : c.toNat < 256) :
    SlotModel.ProcessRun.parentOf m c = KernelObjects.Ramfs.inoParent m c.toNat := by
  have e : (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8 : Addr) =
      BitVec.ofNat 64 (0x222ae0 + 8296 * c.toNat) + 24 := by
    apply BitVec.eq_of_toNat_eq
    rw [parentNat c small,BitVec.toNat_add,BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  unfold SlotModel.ProcessRun.parentOf KernelObjects.Ramfs.inoParent KernelObjects.Ramfs.inodeAddr
  exact congrArg (fun a => memLoad m a 32) e

theorem parentSetup (rs : Direct.ProcessRun.Regs) (m : Ram) (c : BitVec 32) (small : c.toNat < 256) :
    SlotModel.ProcessRun.parentOf (SlotModel.ProcessRun.setupRam rs m) c =
      SlotModel.ProcessRun.parentOf m c := by
  have ia := parentNat c small
  unfold SlotModel.ProcessRun.parentOf SlotModel.ProcessRun.setupRam SlotModel.ProcessRun.getcwdFrameRam
  simp (disch := (unfold Separate; rw [ia]; simp only [BitVec.reduceToNat]; omega)) only [read_past]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

end Kernel.Proofs.Direct.RunGuardCold.Fresh
