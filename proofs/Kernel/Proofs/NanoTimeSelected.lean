import Kernel.Proofs.NanoTimeRetired
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.NanoTimeComplete
import Kernel.Proofs.NanoTimeFootprint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c d : PlatformState} {u : Fin 16} {ip : Addr}
variable {i j k q l : Nat} {o : StepObs}

abbrev Interval (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i j k : Nat) (u : Fin 16) (b : PlatformState)
    (q : Nat) (c : PlatformState) :=
  Span e sig (ClockStep w e sig model i j k u (view b)) i b q c

theorem Interval.backing (path : Interval w e sig model i j k u b q c) :
    Direct.HighCert.Backing b.cpu.external c.cpu.external := by
  intro p hp
  exact path.fold (fun _ z => (peek z.cpu.external p).isSome) hp
    (fun _ _ _ _ pre _ hit => hit.kernel.trace.present pre)

theorem descriptor_step (hw : valid w) (bar : c.nic.cfg.mmioBase = w.nicMmioBase)
    (step : ClockStep w e sig model i j k u (view b) l c d o) :
    Frame Descriptors.Area c.cpu.external d.cpu.external := by
  intro p hp
  have trace := step.kernel.trace
  have dma := trace.dma
  rw [(raised_fields (sig l) c).1] at dma
  have prot : UserState.Protected p := .inr hp
  apply trace.replays.unchangedRead trace.edge dma bar (prot.off_nic hw)
  apply MacLog.select.empty.mpr
  intro v store
  have outside : ¬ NmiFrameBytes awsInterruptProfile p := by
    rw [InterruptFrame.inside]
    unfold Descriptors.Area at hp
    omega
  have target := (trace.journal store (Workspace.descriptors hp) outside).target
  have high := (UserState.slot_high target.address.slot).1
  unfold Descriptors.Area at hp
  omega

theorem Interval.descriptors (path : Interval w e sig model i j k u b q c)
    (hw : valid w) (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    Frame Descriptors.Area b.cpu.external c.cpu.external := by
  refine (path.fold (fun _ z => z.nic.cfg.mmioBase = w.nicMmioBase ∧
    Frame Descriptors.Area b.cpu.external z.cpu.external) ⟨bar,.refl _⟩ ?_).2
  rintro _ _ _ _ ⟨mmio,prev⟩ edge hit
  exact ⟨by rw [edge.timing.2.2.1,mmio],prev.trans (descriptor_step hw mmio hit)⟩

theorem Scheduled.memory (out : Scheduled w e sig model i j k u ip b q c)
    (path : Interval w e sig model i j k u b q c)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) (old : UserRun.UserMemory b.cpu.external) :
    UserRun.UserMemory c.cpu.external := by
  refine ⟨old.holes.slot out.kept.tables,old.installed.frame ?_,
    fun p hp => path.backing p (old.trap p hp),out.ready.backed,
    fun v p hp => path.backing p (old.slots v p hp)⟩
  apply (path.descriptors out.ready.world bar).mono
  intro p hp
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
  unfold Descriptors.Area
  omega

theorem Scheduled.resources (out : Scheduled w e sig model i j k u ip b q c)
    (layout : UserMap.LayoutWords b.cpu.external) : Resources e sig model k c.cpu.external := by
  obtain ⟨_,_,_,reply,stored⟩ := out.answer
  refine ⟨out.clock,(reply.layout layout).frame (stored.frame.mono ?_),out.ready.aperture⟩
  intro p hp
  unfold UserMap.layoutArea Window at hp
  refine ⟨.inr (.inr (.inl (by unfold inData; omega))),?_⟩
  rw [SysTransition.rax_nat]
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
