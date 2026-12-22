import Kernel.Proofs.SysTransitionReadStores
import Kernel.Proofs.SysTransitionReadCallTame
import Kernel.Proofs.DwordCompareWriteStack
import Kernel.Proofs.HighCopyWritePool
import Kernel.Proofs.RegistryNic

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {x : View} {a ret base : Addr}

theorem PoolLog.not_dma {p : Addr} {v : UInt8} (h : HighCopy.PoolLog w p v) :
    ¬ Direct.HighCert.Dma p := by
  intro d
  unfold Direct.HighCert.Dma at d
  unfold HighCopy.PoolLog at h
  omega

theorem PoolLog.not_nic (hw : valid w) {p : Addr} {v : UInt8} (h : HighCopy.PoolLog w p v) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold HighCopy.PoolLog at h
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe p
  unfold DeviceSafe
  omega

theorem frame_away (lo : 0x1220000 ≤ base.toNat) (hi : base.toNat + 8 ≤ 0x1240000) :
    ∀ i, i < 8 → ¬ ParkKeep (base + BitVec.ofNat 64 i) := by
  intro i hi8 hp
  apply park_kstack _ hp
  have e := addr_sum base i (by omega)
  unfold StackCopy.KStack
  omega

theorem ip202720_tame : StackCopy.Tame 0x202720 (Form.push 0x55) := by
  refine ⟨by decide,fun s h => ?_⟩
  have eq : (fun s => StackCopy.mxField ((Form.push 0x55).book s)) = StackCopy.mxField := rfl
  have e := congrFun eq s
  unfold StackCopy.mxField at e
  rw [e]
  exact h

end Kernel.Proofs.Direct.SlotModel.SysTransition
