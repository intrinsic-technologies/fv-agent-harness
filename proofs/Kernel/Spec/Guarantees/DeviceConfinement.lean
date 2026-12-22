import Kernel.Spec.Guarantees.Common
import Kernel.Spec.Guarantees.Dma

/-!
The machine has no IOMMU. The device model follows whatever address it is given, so confinement
is an obligation on the kernel, not a property of the model.
-/

set_option autoImplicit false

namespace Kernel.Spec.Guarantees

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement

namespace DeviceControl

private def cfg : Ena.Config :=
  { mac := PacketFilter.zeroMac, barAligned := by decide, inPciHole := by decide,
    dmaBelowHole := by decide }

private def putU32 (r : Ram) (addr val : Nat) : Ram :=
  (List.range 4).foldl
    (fun m i => m.insert (BitVec.ofNat 64 (addr + i)) ((val >>> (8 * i)).toUInt8)) r

/-- `7` is the request id. -/
private def ram : Ram :=
  let bar := cfg.mmioBase.toNat
  let r := (Ena.initializeBar0 cfg ({} : Ram)).ram
  let r := putU32 (putU32 r (bar + Ena.Reg.mmioResp) 0x5000) (bar + Ena.Reg.mmioResp + 4) 0
  putU32 r (bar + Ena.Reg.mmioRead) ((Ena.Reg.caps <<< 16) ||| 7)

private def strayStores : List (Nat × UInt8) :=
  ((Ena.deviceJournal cfg {} ram none {}).filter
    (fun x => !(cfg.inDma x.addr.toNat 1) && x.addr.toNat < 0x10000)).map
    (fun x => (x.addr.toNat, x.value))

#guard strayStores ==
  [(0x5004, 0x28), (0x5005, 0x30), (0x5006, 0), (0x5007, 0),
   (0x5002, 8), (0x5003, 0), (0x5000, 7), (0x5001, 0)]

end DeviceControl

namespace Dma

def region (w : InitialWorld) (x : Ena.DmaWrite) : Prop :=
  match x.cause with
  | .other =>
    (⟨w.nicMmioBase, enaBarSize⟩ : PhysRange).contains x.addr ∨
    within x enaDmaBase 8 ∨
    within x enaAcqBase (32 * 64)
  | .aenq p => within x (enaAenqBase + 64 * (p % 16)) 64
  | .bufferOnly _ id | .payload _ id => id < 32 ∧ within x (enaRxBufBase + 2048 * id) 2048
  | .rxCq _ _ p => within x (enaRxCqBase + 16 * (p % 256)) 16
  | .txCq _ p _ => within x (enaTxCqBase + 8 * (p % 256)) 8

end Dma

/-- Trusts the hand-written device model for which addresses the device derives from what the
driver gave it. A device that ignores its own registers is outside the model. -/
def DeviceWriteConfined (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ (k + 1) →
      ∀ x ∈ (obsWith env sig b₀ k).deviceJournal,
        NicMemory art w x.addr ∧ Dma.region w x

/-- This is about influence, not a list of the addresses the device reads: a read outside the
device's memory whose result the device does not use is not ruled out. The device model keeps
no journal of device reads. -/
def DeviceReadConfined (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ (k : Nat) (m other : Ram), CoveredPrefix env sig b₀ (k + 1) →
      let b := steppedWith env sig b₀ k
      let u := env.nicInput b.stepNum
      let frame := env.rxFrames b.stepNum
      retiredMemory env b = some m →
      AgreeOn (NicMemory art w) other m →
      let io := Ena.applyBar0Writes b.nic.cfg b.nic.dev m u
      let io' := Ena.applyBar0Writes b.nic.cfg b.nic.dev other u
      let rx := Ena.deliverAsyncRx b.nic.cfg io.nic io.ram frame u
      let rx' := Ena.deliverAsyncRx b.nic.cfg io'.nic io'.ram frame u
      io'.nic = io.nic ∧ io'.mmioWrites = io.mmioWrites ∧ io'.txFrames = io.txFrames ∧
      io'.journal = io.journal ∧
      rx'.nic = rx.nic ∧ rx'.rxFrames = rx.rxFrames ∧ rx'.journal = rx.journal

structure DeviceConfinement (art : KernelArtifact) : Prop where
  writes : DeviceWriteConfined art
  reads  : DeviceReadConfined art

end Kernel.Spec.Guarantees
