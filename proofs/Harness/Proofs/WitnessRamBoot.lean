import Harness.Proofs.IrqBootExec
import Harness.Proofs.IrqReleaseBoot
import Harness.Proofs.IrqBootLinks
import Harness.Spec.Platform.BusChunks
import Harness.Proofs.BusImage
import X86Proofs.Step.FetchImm
import Harness.Proofs.BusPhysical
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import Harness.Proofs.IrqView
import Harness.Proofs.PipeStackStores
import Harness.Proofs.WitnessRamCacheBoot
import Harness.Proofs.BootInductReleaseRamSystem
import Harness.Proofs.BootInductReleaseSendHeader
import Harness.Proofs.IrqPipe
import Harness.Proofs.IrqCuts
import Harness.Proofs.IrqFiniteReplay
import Harness.Proofs.BootInductTrace
import Harness.Proofs.BootInductReleaseDelivery
import Harness.Proofs.WitnessSessionLanding
import Harness.Proofs.BootInductTraceTransport
import Harness.Proofs.IrqPhysicalDispatch
import Harness.Proofs.IrqMaskedPrefix
import Harness.Proofs.IrqLocality
import Harness.Proofs.BootInductHardwareState
import Harness.Proofs.BootInductReleaseEntry
import Harness.Proofs.BootInductHardwareRamControls
import Harness.Proofs.IrqPending

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 32768
set_option maxHeartbeats 4400000

namespace JobChannel.HTTPS.Agent.Release.RamScoped
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open _root_.JobChannel.Harness Low Unified Disclosure BootInduct
open Low.Sched (M)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

open Witness

variable {sig : SignalSchedule} {start : Nat}

noncomputable def bootView (kernel : Kernel) (s : ScheduleAt sig start) : Irq.View :=
  (phase_from_boot kernel s).2.1.view ⟨kernel⟩

def BootRun (kernel : Kernel) (s : ScheduleAt sig start) : Prop :=
  let r := Witness.boot kernel sig
  let v := bootView kernel s
  @RamActive (binding r 0) (stage r 0) ∧
  ReturnSlot.Controls (r.state 0).cpu ∧ Irq.HardwareInputs r start ∧
  Release.PrefixView v ∧ (∀ t, v.cut t = start+t ∧ v.hit t = start+t) ∧
  ∃ k > 0, ∃ seen : BootWitness r (v.cut k),
    let a := v.cut k
    let cpu := RamSystem.canonical seen.controller a
    let m := RamSystem.prelude seen.controller a
    ∃ b z, Gate.Steps (Core.start r a Witness.bootTask) cpu m ∧
      Send.Header cpu b z Witness.bootTask ∧ Send.SuccessAt cpu Witness.bootTask ∧
      ∀ n, Core.Projected r a n Witness.bootTask m → Core.Emits r a n (Controller.owner Witness.bootTask)

theorem bootRun (kernel : Kernel) (s : ScheduleAt sig start) : BootRun kernel s := by
  let r := Witness.boot kernel sig
  let o : ScheduledKernel r := ⟨kernel⟩
  obtain ⟨hw,h,sim,k,pos,seen,_⟩ := activeHarnessWitness_firstStep kernel s
  exact ⟨RamActive.initial r,ReturnSlot.initialControls r,hw,sim,h.cuts o,k,pos,
    seen,RamSystem.canonical_spec seen.controller _⟩

theorem quietBoot : ScheduleAt noSignals 0 := .inl ⟨rfl,rfl⟩
theorem interruptBoot : ScheduleAt signals 2 := .inr ⟨rfl,rfl⟩

def BootPair (kernel : Kernel) : Prop :=
  let a := Witness.boot kernel noSignals
  let b := Witness.boot kernel signals
  b = {a with signals := signals} ∧
  BootRun kernel quietBoot ∧ BootRun kernel interruptBoot ∧ Interrupted b ∧
  ∃ j > 2, FirstUser b.state j ∧ (b.state j).cpu.Current_Event = .Interrupt_Event

theorem activeBootPair_of_kernel (kernel : Kernel) : BootPair kernel := by
  obtain ⟨same,_,_,irq,_,j,late,seen,pending⟩ := activeHarnessBootWitness kernel
  exact ⟨same,bootRun kernel quietBoot,bootRun kernel interruptBoot,irq,
    j,late,seen.entered.first,pending⟩

end JobChannel.HTTPS.Agent.Release.RamScoped
