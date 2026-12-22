import Harness.Spec.Agent.BootWitness
import Harness.Spec.Agent.LivePolicy

variable [deployment : Harness.Spec.Deployment]

/-! A cut at step `t` includes states through `t` and the transitions at indices strictly
below `t`. The signal schedule is unrestricted: a non-maskable interrupt can arrive at every
opportunity, even during boot. -/

set_option autoImplicit false
namespace Harness.Spec.Headline

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.PacketFilter Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Harness.Spec.Runtime JobChannel.HTTPS.Agent

def PinnedRun (r : KernelRun) (ed : JobChannel.Controller.Edition) : Prop :=
  r.world.elfService = Harness.Spec.Images.Service.image ∧
  r.world.elfTools = ToolsElf.image ∧
  r.world.elfController = JobChannel.Controller.Built.image ed

def userStart (r : KernelRun) (t : Nat) : Nat :=
  ((List.range t).find? fun j => (r.state j).cpu.CPL == 3).getD t

/-- Publications are counted separately from emissions because the card can fetch a
pending frame while a different process runs. -/
def FramesFromService (r : KernelRun) (t : Nat) : Prop :=
  Transport.emissions r.state r.obs t ∧
  ∀ j < t,
    EmittedFramesAllowed (effectiveCfg large r.world.deviceMac) (r.obs j) ∧
    ∀ e ∈ Tx.txDoorbellWrites (r.obs j),
      Transport.publication KernelLinkMap.pinned large r.world r.state r.obs j e

def RoleRights (r : KernelRun) (t : Nat) : Prop :=
  let lm := KernelLinkMap.pinned
  let b := r.state t
  b.cpu.CPL = 3 →
    Harness.Spec.Confinement.LivePolicy r t ∧
    Transport.pipeChannelTopology lm r.state t ∧
    (∃ i, Transport.active b i ∧ Transport.procField lm b i lm.procStateOff = 1 ∧
      userMappingsConfined b i) ∧
    ∀ i, Transport.live lm b i → i.val < 3 → Transport.original lm r.state t i

def HiddenReadsConfined (r : KernelRun) (t : Nat) : Prop :=
  ∀ j ≤ t,
    let b := steppedWith r.env r.signals r.initial j
    b.cpu.CPL = 3 → ∀ i, Transport.active b i →
      let hidden := HiddenFromSlot large i
      GapIndependent r.env b hidden ∧
      (j < t → ∀ m : Ram, SameBacking m b.cpu.external →
        AgreeOutside hidden m b.cpu.external →
        StepResultAgreesOutside hidden (Platform.step r.env b)
          (Platform.step r.env { b with cpu := { b.cpu with external := m } }))

def WritesConfined (r : KernelRun) (t : Nat) : Prop :=
  ∀ j < t,
    let b := r.state j
    let c := r.state (j + 1)
    (∀ x ∈ (r.obs j).deviceJournal, NicMemory large r.world x.addr ∧ Dma.region r.world x) ∧
    (b.cpu.CPL = 3 → ∀ i, Transport.active b i →
      SystemRegistersEq b.cpu c.cpu ∧
      (∀ p v, (p, v) ∈ storesAt r.env (steppedWith r.env r.signals r.initial j) →
        (large.layout.slotRange i).contains p ∨
        (c.cpu.CPL = 0 ∧ (TrapFrameBytes large.layout p ∨
          (NmiDeliveredAt r.env r.signals r.initial j ∧ NmiFrameBytes awsInterruptProfile p)))) ∧
      ((c.cpu.CPL = 3 ∧
        AgreeOutside (fun p => (large.layout.slotRange i).contains p ∨ NicMemory large r.world p)
          c.cpu.external b.cpu.external) ∨
       (c.cpu.CPL = 0 ∧ KernelGate large c.cpu.RIP ∧
        AgreeOutside (fun p =>
          (large.layout.slotRange i).contains p ∨ NicMemory large r.world p ∨
          TrapFrameBytes large.layout p ∨
          (NmiDeliveredAt r.env r.signals r.initial j ∧
            (∃ h ≤ j, r.signals h = some .nmi) ∧ NmiFrameBytes awsInterruptProfile p))
          c.cpu.external b.cpu.external)))

def KernelSafeAt (r : KernelRun) (t : Nat) : Prop :=
  let b := r.state t
  let next := steppedWith r.env r.signals r.initial t
  (∀ p v, ElfReadOnlyByte large.kernelBytes p v → PhysicalMemory.read b.cpu.external p = some v) ∧
  interruptFlag b.cpu = 0#1 ∧
  (RetiresAt r.env next ∨ UserGap r.env next) ∧
  (b.cpu.CPL = 0 → ElfExecutableAddr large.kernelBytes b.cpu.RIP ∧ Ring0StepSafe r.env next)

/-- `SameRxHandling` pairs arrivals of equal length with the same non-hash card handling.
It permits neither inserting nor deleting arrivals. -/
def RejectedFramesIsolated (r : KernelRun) (t : Nat) : Prop :=
  let accept := allowedIngressFrame (effectiveCfg large r.world.deviceMac)
  ∀ rx, SameRxHandling accept r.env.nicInput r.env.rxFrames rx →
    let other := { r.env with rxFrames := rx }
    MatchedBoundary r.env r.initial other r.initial r.signals t ∧
    ∀ j ≤ t,
      let a := r.state j
      let b := traceWith other r.signals r.initial j
      (∀ i, AgreeOn (large.layout.slotRange i).contains a.cpu.external b.cpu.external) ∧
      a.cpu.CPL = b.cpu.CPL ∧
      (a.cpu.CPL = 3 → { a.cpu with external := b.cpu.external } = b.cpu) ∧
      AgreeOn (LiveAcceptedRxByte accept r.env r.signals r.initial j)
        a.cpu.external b.cpu.external ∧
      (j < t → SameOutputs (r.obs j) (obsWith other r.signals r.initial j))

end Harness.Spec.Headline
