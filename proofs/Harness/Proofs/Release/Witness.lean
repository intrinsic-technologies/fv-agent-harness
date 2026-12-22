import Harness.Proofs.WitnessBootLaunch
import Harness.Proofs.BootInductReleaseEntry
import Harness.Proofs.IrqReleaseErasedBoot
import Harness.Proofs.IrqPhysicalDispatch
import Harness.Proofs.WitnessBootPoll
import Harness.Proofs.ChannelOps
import Harness.Proofs.IrqErasedCopies
import Harness.Proofs.IrqErasedPipes
import Harness.Proofs.ToolsSharedIO

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Harness.Spec.Runtime Low Unified Disclosure _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace Witness

variable {kernel : Kernel} {r : KernelRun} {x : Session} {k n : Nat}

def ControllerWrite (x : Session) : Prop :=
  x.run.Covered x.clock ∧ ∃ i j, i < j ∧ j < x.steps ∧
    Transport.entered large x.run.state (x.start+i) 2 ∧
    Transport.original KernelLinkMap.pinned x.run.state (x.start+i) 2 ∧
    regRax (x.run.state (x.start+i)).cpu = 1 ∧
    regRdi (x.run.state (x.start+i)).cpu = 1 ∧
    Pipes.written x.run x.start j .request ≠ []

structure BootWitness (r : KernelRun) (k : Nat) : Prop where
  booted : Booted large r.world r.env r.initial
  service : r.world.elfService = synthetic
  controller : r.world.elfController = Controller.Built.image Witness.bootTask
  tools : r.world.elfTools = ToolsElf.image
  tokenFile : r.world.payload 3 = ⟨#[65]⟩
  address : r.world.deviceMac = mac
  safe : Release.ScheduledSafety r
  live : NoNmiFlood r
  entered : BootInduct.Launch r k (BootInduct.outcome r k)
  output : ∃ i < k, (r.obs i).uartWrites ≠ []
  clock : ∀ c : IrqClock r 0, ∃ j > 0, c.cut j = k
  slot : Controller.Slot2.Success Core.home r.world.elfController Witness.bootTask
    (Controller.owner Witness.bootTask) (Core.seed r k)

private theorem observedBoot (kernel : Kernel) (sig : SignalSchedule) (k : Nat) :
    let r := Witness.boot kernel sig
    NoNmiFlood r → BootInduct.Launch r k (BootInduct.outcome r k) →
      (∀ c : IrqClock r 0, ∃ j > 0, c.cut j = k) → BootWitness r k := by
  intro r live entered cut
  exact ⟨r.boot,rfl,rfl,rfl,rfl,rfl,Release.scheduledSafety ⟨kernel⟩,live,entered,
    BootInduct.reported_before_first kernel (fun _ => rfl) entered.first,cut,
    slot_first_request kernel sig k⟩

end Witness

namespace Release
open Witness

theorem activeHarnessBootWitness (kernel : Kernel) :
    let a := Witness.boot kernel noSignals
    let b := Witness.boot kernel signals
    b = {a with signals := signals} ∧
      Irq.HardwareInputs a 0 ∧ (∃ k, BootWitness a k) ∧
      Interrupted b ∧ Irq.HardwareInputs b 1 ∧
      ∃ l > 2, BootWitness b l ∧ (b.state l).cpu.Current_Event = .Interrupt_Event := by
  intro a b
  obtain ⟨liveA,hwA,⟨k,firstA⟩,liveB,irq,hwB,⟨l,firstB⟩⟩ := arrivals kernel
  have late (c : IrqClock b 0) := BootInduct.interrupted_cut kernel (r := b)
    rfl (fun _ => rfl) c firstB.first
  have hl := late (IrqClock.ofNoFlood ⟨kernel⟩ liveB 0)
  refine ⟨rfl,hwA,⟨k,observedBoot kernel _ _ liveA firstA ?_⟩,irq,hwB,
    l,hl.1,observedBoot kernel _ _ liveB firstB ?_,hl.2.2⟩
  · obtain ⟨i,lt,_⟩ := BootInduct.reported_before_first kernel (r := a)
      (fun _ => rfl) firstA.first
    exact fun c => ⟨k,by omega,BootInduct.quiet_cut kernel rfl c k⟩
  · exact fun c => ⟨l-2,by have := hl.1; omega,(late c).2.1⟩

end Release
end JobChannel.HTTPS.Agent
