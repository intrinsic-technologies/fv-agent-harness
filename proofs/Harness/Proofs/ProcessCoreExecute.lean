import Harness.Proofs.ProcessCorePosition
import Harness.Proofs.ProcessSlotEffect
import Harness.Proofs.SpecBridge.Controller

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.Broker.Linked.Binary JobChannel.Startup JobChannel.Controller
open _root_.Harness.Proofs.ProcessSlotTransport
open _root_.Harness.Proofs.SpecBridge.Controller (slotReadyToStep_iff)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {r : KernelRun} {k n i j : Nat} {s t u : CPU}
  {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}

@[instance_reducible] def PhysicalBindings (r : KernelRun) (j : Nat) : Bindings :=
  mkStepBindings r.env.staticBindings (steppedWith r.env r.signals r.initial j).tsc

def Supported (r : KernelRun)
    (forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop) :=
  ∀ j off bytes (s : CPU), s.RIP = pcAt off → Compiled.Encoding off bytes → Compiled.Access off s →
    (bytes = [0xc3] → (X86Proofs.stackTop s).toNat < Virtual.ceiling) →
    forms Slot3.profile (PhysicalBindings r j) (Compiled.incoming (pcAt off)).getLsbD
      s bytes (Compiled.outgoing off).getLsbD

theorem Supported.at_instruction (supported : Supported r forms) (j : Nat)
    {op : ToolsArgs.Instruction (Virtual.Slot Core.home Slot2.pages)}
    (h : Compiled.Executed op s t) :
    forms Slot3.profile (PhysicalBindings r j) (LiveFlags s)
      s op.raw (Compiled.outgoing op.off).getLsbD := by
  rw [LiveFlags,h.atPC]
  exact supported j op.off op.raw s h.atPC h.encoding h.access h.target

private theorem guest_step {op : ToolsArgs.Instruction (Virtual.Slot Core.home Slot2.pages)}
    (h : Compiled.Executed op s t) :
    @Kernel.Spec.Machine.stepTo (Virtual.Slot Core.home Slot2.pages) _ Slot3.profile
      (@Virtual.walk Core.home Slot2.pages Slot3.profile)
      (@Virtual.delivery Core.home Slot2.pages Slot3.profile) s t :=
  (_root_.Harness.Proofs.MachineBridge.stepTo_iff s t).mpr h.step

set_option maxHeartbeats 900000 in
theorem Position.physical (z : Position r k n j s) (trace : Scheduled r k n)
    (transport : SlotTransportFor forms) (supported : Supported r forms) (lt : j < n)
    (go : (steppedWith r.env r.signals r.initial (k+j)).cpu.Current_Event ≠ .NMI_Event)
    {op : ToolsArgs.Instruction (Virtual.Slot Core.home Slot2.pages)}
    (h : Compiled.Executed op s t) :
    User r.state (k+j+1) 2 ∧ ExecClear (r.state (k+j+1)).cpu ∧
    Aligned (LiveFlags t) (r.state (k+j+1)) t := by
  have a := aligned_iff.mp z.matched
  have root := trace.view.root 2 (k+j) (by omega) (by omega) z.user
  have machine := guest_step h
  have events := (Kernel.Proofs.Direct.ProcessBoundary.steppedReady (boot_fixed r)
    (trace.covered.mono (show k+j ≤ k+n by omega)) z.user).event
  have allowed : (steppedWith r.env r.signals r.initial (k+j)).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial (k+j)).cpu.Current_Event = .Interrupt_Event :=
    by
      rcases events with no | intr | nmi
      · exact .inl no
      · exact .inr intr
      · exact (go nmi).elim
  have issued := trace.view.user 2 (k+j) (by omega) (by omega) z.user
  have res := transport Slot3.profile r.world r.env r.signals r.initial (k+j)
    2 Core.home Slot2.pages r.boot s t op.raw (LiveFlags s) (Compiled.outgoing op.off).getLsbD
    (trace.covered.mono (show k+j+1 ≤ k+n by omega)) z.user issued allowed
    (trace.masked z.hi) z.clear root a.1
    ((slotReadyToStep_iff s).mpr h.ready) a.2 (supported.at_instruction (k+j) h)
    (code_at h) machine
    ((slotReadyToStep_iff t).mpr h.effect.1)
  have keep : ∀ b, LiveFlags t b = true → (Compiled.outgoing op.off).getLsbD b = true :=
    fun _ bit => h.flags.bit bit
  exact ⟨res.1,res.2.1,aligned_iff.mpr ⟨res.2.2.2.1,res.2.2.2.2.mono keep⟩⟩

theorem Position.execute (p : Position r k n i s) (trace : Scheduled r k n)
    (transport : SlotTransportFor forms) (supported : Supported r forms)
    (step : Compiled.Step s t) : Reaches r k n i t := by
  rcases p.ready trace with done | ⟨j,idle,z,lt,go⟩
  · exact .inl done
  obtain ⟨op,h⟩ := step
  have res := z.physical trace transport supported lt go h
  exact (z.successor lt res.1 res.2.1 res.2.2).prepend idle

theorem Position.follow {c : Region} (p : Position r k n i s) (trace : Scheduled r k n)
    (transport : SlotTransportFor forms) (supported : Supported r forms)
    (path : Compiled.Route c s t) : Reaches r k n i t := by
  induction path generalizing i with
  | nil => exact .inr ⟨i,⟨Nat.le_refl _,fun _ lo hi => False.elim (by omega)⟩,p⟩
  | cons _ step _ ih =>
    rcases p.execute trace transport supported step with done | ⟨j,idle,z⟩
    · exact .inl done
    · exact (ih z).prepend idle

end JobChannel.HTTPS.Agent.ProcessCore
