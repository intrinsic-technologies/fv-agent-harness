import Harness.Proofs.ProcessTransportConnectResume

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Platform
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {home : Window.Home} {pages : Window.Present} {p : Fin 16}
    {s t : Virtual.Cpu home pages} {trace : TraceStates} {k l : Nat} {x y : PlatformState}
    {ptr : Word} {n : Nat} {out : Word → Prop} {known more : Nat → Bool}

variable (before : Agree p known s (trace k)) (ready : ReadyToStep s)
    (map : WindowMapped pages p (trace k).cpu.external) (live : BoundaryBacked p (trace l))
    (call : Kernel.Proofs.Direct.ProcessSwitch.ServiceCallResume trace p k l)
include before ready map live call

theorem resumeClock (number : gpr s 0 = 32)
    (span : Window.Span pages (gpr s 6).toNat 16) :
    ∃ t, SlotReturn p trace k l s t (gpr s 6) 16 := by
  have nr : ProcessView.nr trace k = 32 := by
    change (trace k).cpu.GPR[0].toNat = _
    rw [← before.regs.gpr ⟨0,by decide⟩]
    change (gpr s 0).toNat = _
    rw [number]; rfl
  refine resumeBounded before ready map live call (by rw [nr]; decide) span ?_
  intro z
  unfold ProcessView.nr at nr
  simp only [ProcessView.output,nr]
  rw [← before.regs.gpr ⟨6,by decide⟩]
  exact fun h => h

theorem resumeReceive (number : gpr s 0 = 35)
    (span : Window.Span pages (gpr s 7).toNat (gpr s 6).toNat) :
    ∃ t, SlotReturn p trace k l s t (gpr s 7) (gpr s 6).toNat := by
  have nr : ProcessView.nr trace k = 35 := by
    change (trace k).cpu.GPR[0].toNat = _
    rw [← before.regs.gpr ⟨0,by decide⟩]
    change (gpr s 0).toNat = _
    rw [number]; rfl
  refine resumeBounded before ready map live call (by rw [nr]; decide) span ?_
  intro z
  unfold ProcessView.nr at nr
  simp only [ProcessView.output,nr]
  rw [← before.regs.gpr ⟨6,by decide⟩,← before.regs.gpr ⟨7,by decide⟩]
  exact fun h => h

theorem resumeRandom (number : gpr s 0 = 33) (size : gpr s 6 = 6)
    (span : Window.Span pages (gpr s 7).toNat 6) :
    ∃ t, SlotReturn p trace k l s t (gpr s 7) 6 := by
  have nr : ProcessView.nr trace k = 33 := by
    change (trace k).cpu.GPR[0].toNat = _
    rw [← before.regs.gpr ⟨0,by decide⟩]
    change (gpr s 0).toNat = _
    rw [number]; rfl
  refine resumeBounded before ready map live call (by rw [nr]; decide) span ?_
  intro z
  unfold ProcessView.nr at nr
  simp only [ProcessView.output,nr]
  rw [← before.regs.gpr ⟨6,by decide⟩,← before.regs.gpr ⟨7,by decide⟩]
  change ProcessView.Buffer _ _ _ (min (gpr s 6).toNat 4096) _ → _
  rw [size]
  exact fun h => h

end JobChannel.HTTPS.Agent.ServiceElf.Transport
