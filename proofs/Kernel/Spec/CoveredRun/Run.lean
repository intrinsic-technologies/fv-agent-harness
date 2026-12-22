import Kernel.Spec.Guarantees.Arrivals
import Kernel.Spec.Guarantees.AwsInterruptProfile
import Kernel.Spec.Guarantees.DeviceConfinement
import Kernel.Spec.Guarantees.IngressBytes
import Kernel.Spec.Guarantees.Interrupts
import Kernel.Spec.Guarantees.Transport

/-!
A covered prefix of length `t` includes states through `t` and steps strictly
before `t`.
-/

set_option autoImplicit false
namespace Kernel.Spec.CoveredRun

open X86.Machine Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.PacketFilter Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

structure Run (a : KernelArtifact) where
  world : InitialWorld
  env : PlatformEnv
  initial : PlatformState
  signals : SignalSchedule
  boot : Booted a world env initial

variable {a : KernelArtifact}

def Run.state (r : Run a) := traceWith r.env r.signals r.initial
def Run.obs (r : Run a) := obsWith r.env r.signals r.initial
abbrev Run.Covered (r : Run a) := CoveredPrefix r.env r.signals r.initial

/-- System call 34 is the network send. -/
def TriggerFromServiceSend (r : Run a) (k : Nat) (e : Ena.MmioWriteEvent) : Prop :=
  let f := Transport.submitted (r.state k) e.value.toNat
  Tx.txDoorbellWrites (r.obs k) = [e] ∧
  allowedEgressFrame (effectiveCfg a r.world.deviceMac) f = true ∧
  ∃ c, Transport.request KernelLinkMap.pinned a r.state c k 34 ∧
    (regRsi (r.state c).cpu).toNat = f.size ∧
    (∀ u, c ≤ u → u < k → Tx.txDoorbellWrites (r.obs u) = []) ∧
    ∀ i : Fin f.size, PageTable.userMappedByte (r.state c).cpu.external
      ((regRdi (r.state c).cpu).toNat + i.val) f[i.val]

/-- The card can fetch a pending frame while a different process runs. -/
def FramesFromService (r : Run a) (t : Nat) : Prop :=
  Transport.emissions r.state r.obs t ∧
  ∀ j < t,
    EmittedFramesAllowed (effectiveCfg a r.world.deviceMac) (r.obs j) ∧
    ∀ e ∈ Tx.txDoorbellWrites (r.obs j), TriggerFromServiceSend r j e

/-- This says nothing about what the kernel copies to a program in a system call. -/
def HiddenReadsConfined (r : Run a) (t : Nat) : Prop :=
  ∀ j ≤ t,
    let b := steppedWith r.env r.signals r.initial j
    b.cpu.CPL = 3 → ∀ i : Fin 16, Transport.active b i →
      let hidden := HiddenFromSlot a i
      GapIndependent r.env b hidden ∧
      (j < t → ∀ m : Ram, SameBacking m b.cpu.external →
        AgreeOutside hidden m b.cpu.external →
        StepResultAgreesOutside hidden (Platform.step r.env b)
          (Platform.step r.env { b with cpu := { b.cpu with external := m } }))

/-- Unless the kernel is running in the service address space, changing only
the contents of `/secret/api_token` (inode 3) preserves the complete step
observation and every part of the next state outside those bytes. -/
def TokenFileIsolated (r : Run a) (t : Nat) : Prop :=
  ∀ k < t,
    let x := steppedWith r.env r.signals r.initial k
    x.cpu.CPL ≠ 0 ∨ x.cpu.CR3 ≠ a.layout.slotPml4 0 →
    ∀ m : Ram, SameBacking m x.cpu.external →
      AgreeOutside (r.world.inPayload 3) m x.cpu.external →
      ∃ z, Platform.step r.env { x with cpu := { x.cpu with external := m } } =
        .next z (r.obs k) ∧ StatesAgreeOutside (r.world.inPayload 3) (r.state (k + 1)) z

def WritesConfined (r : Run a) (t : Nat) : Prop :=
  ∀ j < t,
    let b := r.state j
    let c := r.state (j + 1)
    (∀ x ∈ (r.obs j).deviceJournal, NicMemory a r.world x.addr ∧ Dma.region r.world x) ∧
    (b.cpu.CPL = 3 → ∀ i : Fin 16, Transport.active b i →
      SystemRegistersEq b.cpu c.cpu ∧
      (∀ p v, (p, v) ∈ storesAt r.env (steppedWith r.env r.signals r.initial j) →
        (a.layout.slotRange i).contains p ∨
        (c.cpu.CPL = 0 ∧ (TrapFrameBytes a.layout p ∨
          (NmiDeliveredAt r.env r.signals r.initial j ∧ NmiFrameBytes awsInterruptProfile p)))) ∧
      ((c.cpu.CPL = 3 ∧
        AgreeOutside (fun p => (a.layout.slotRange i).contains p ∨ NicMemory a r.world p)
          c.cpu.external b.cpu.external) ∨
       (c.cpu.CPL = 0 ∧ KernelGate a c.cpu.RIP ∧
        AgreeOutside (fun p =>
          (a.layout.slotRange i).contains p ∨ NicMemory a r.world p ∨
          TrapFrameBytes a.layout p ∨
          (NmiDeliveredAt r.env r.signals r.initial j ∧
            (∃ h ≤ j, r.signals h = some .nmi) ∧ NmiFrameBytes awsInterruptProfile p))
          c.cpu.external b.cpu.external)))

/-- There is no premise that interrupts eventually stop. -/
def KernelSafeAt (r : Run a) (t : Nat) : Prop :=
  let b := r.state t
  let next := steppedWith r.env r.signals r.initial t
  (∀ p v, ElfReadOnlyByte a.kernelBytes p v → PhysicalMemory.read b.cpu.external p = some v) ∧
  interruptFlag b.cpu = 0#1 ∧
  (RetiresAt r.env next ∨ UserGap r.env next) ∧
  (b.cpu.CPL = 0 → ElfExecutableAddr a.kernelBytes b.cpu.RIP ∧ Ring0StepSafe r.env next)

/-- The pairing relation compares arrivals of equal length with the same
non-hash card handling. It permits neither inserting nor deleting arrivals. -/
def RejectedFramesIsolated (r : Run a) (t : Nat) : Prop :=
  let accept := allowedIngressFrame (effectiveCfg a r.world.deviceMac)
  ∀ rx, SameRxHandling accept r.env.nicInput r.env.rxFrames rx →
    let other := { r.env with rxFrames := rx }
    MatchedBoundary r.env r.initial other r.initial r.signals t ∧
    ∀ j ≤ t,
      let left := r.state j
      let b := traceWith other r.signals r.initial j
      (∀ i, AgreeOn (a.layout.slotRange i).contains left.cpu.external b.cpu.external) ∧
      left.cpu.CPL = b.cpu.CPL ∧
      (left.cpu.CPL = 3 → { left.cpu with external := b.cpu.external } = b.cpu) ∧
      AgreeOn (LiveAcceptedRxByte accept r.env r.signals r.initial j)
        left.cpu.external b.cpu.external ∧
      (j < t → SameOutputs (r.obs j) (obsWith other r.signals r.initial j))

end Kernel.Spec.CoveredRun
