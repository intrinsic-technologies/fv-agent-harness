import Kernel.Proofs.Effects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {b c : PlatformState} {t : BusCpu} {e : PlatformEnv}

abbrev MemoryOnly := NoPort

omit [Kernel.Proofs.NetworkConfig] in
theorem MemoryOnly.empty {old new : Events} (h : MemoryOnly old new) :
    extractNewPortReads old.length new = [] ∧ extractNewPortWrites old.length new = [] :=
  NoPort.empty h

structure Serviced (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (t : BusCpu)
    (c : PlatformState) : Prop where
  exactStep : Kernel.Proofs.Checked.Platform.step e b = .next c {}
  cold : Service.Cold w c
  cpu : c.cpu = {t with external := t.external.ram}
  nic : c.nic = b.nic
  cursor : c.rxCursor = b.rxCursor
  safe : Ring0StepSafe e b
  time : c.tsc = tscAfter e b 1
  index : c.stepNum = b.stepNum + 1

omit [Kernel.Proofs.NetworkConfig] in
theorem service (hw : valid w) (cold : Service.Cold w b) (step : BusStep e b t)
    (cs : b.cpu.CS = kcs) (priv : t.CPL = 0)
    (keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram)
    (uart : t.external.writesRev = [])
    (log : MemoryOnly b.cpu.traceEventsRev t.traceEventsRev) :
    Serviced w e b t (complete e b t).1 := by
  have h := Service.idle (e := e) (t := t) cold (cold.support keep)
  have quiet : (complete e b t).2 = {} := by
    obtain ⟨r,p⟩ := log.empty
    have rd : (complete e b t).2.portReads = [] := r
    have wr : (complete e b t).2.portWrites = [] := p
    have u : (complete e b t).2.uartWrites = [] := by
      change t.external.writesRev.reverse = []
      rw [uart]; rfl
    have mm := h.mmio
    have tx := h.tx
    have rx := h.rx
    have jr := h.journal
    generalize (complete e b t).2 = o at *
    cases o; simp_all only
  refine ⟨by rw [step.retire,quiet],Service.preserve (e := e) (t := t) hw cold keep,?_,
    h.nic,h.cursor,step.safe (by rw [cs]; rfl) (.inl priv),rfl,rfl⟩
  exact congrArg (fun m => {t with external := m}) h.ram

end Kernel.Proofs.Direct.Nmi
