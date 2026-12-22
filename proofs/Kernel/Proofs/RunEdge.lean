import Kernel.Proofs.NmiTracked
import Kernel.Proofs.LiveCertificateReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure RunControl (b : PlatformState) : Prop where
  text : b.cpu.CPL = 0 → inText b.cpu.RIP
  masked : interruptFlag b.cpu = 0#1

structure RunEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  safe : b.cpu.CPL = 0 → Ring0StepSafe e (raiseSignal (sig k) b)
  frame : Frame (Fixed w) b.cpu.external c.cpu.external
  ports : NoPortIo o
  bar : ∀ i : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some i →
    i.val ≠ 0 → o.mmioWrites = []
  round : Resume.Delivered b c → ∃ z r, Resume.RoundTrip w e sig k b c z o r
  replay : ∀ y, StatesAgreeOutside (w.inPayload 3) (raiseSignal (sig k) b) y →
    SameBacking (raiseSignal (sig k) b).cpu.external y.cpu.external →
    ((raiseSignal (sig k) b).cpu.CPL ≠ 0 ∨
      (raiseSignal (sig k) b).cpu.CR3 ≠ c6iMetalLayout.slotPml4 0) →
    ∃ z, Kernel.Proofs.Checked.Platform.step e y = .next z o ∧ StatesAgreeOutside (w.inPayload 3) c z

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b c d : PlatformState} {k : Nat} {o : StepObs} {t : BusCpu}
variable {I : Invariant}

theorem RunEdge.cold (h : Nmi.Tracked w e sig k b c o) :
    RunEdge w e sig k b c o := by
  refine ⟨fun _ => h.cold.safe,h.cold.frame,?_,?_,h.round,?_⟩
  · rw [h.cold.quiet]
    exact ⟨rfl,rfl⟩
  · intro _ _ _
    rw [h.cold.quiet]
  · intro y same _ _
    obtain ⟨z,step,rel,_⟩ := h.cold.secret.paired y same
    exact ⟨z,step,rel⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem RunEdge.live (h : Live.Tracked w e sig k b c o) :
    RunEdge w e sig k b c o := by
  refine ⟨fun _ => h.safe,h.frame,⟨h.quiet.1,h.quiet.2.1⟩,fun _ _ _ => h.quiet.2.2,h.round,?_⟩
  intro y same _ other
  cases h.fileStep with
  | service ring root _ => exact (other.elim (· ring) (· root)).elim
  | independent replay =>
    obtain ⟨z,step,rel,_⟩ := replay.paired y same
    exact ⟨z,step,rel⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BusStep.safeRing (h : BusStep e b t) (safe : Ring0StepSafe e b) :
    t.CPL = 0 ∨ t.CPL = 3 := by
  letI : Bindings := mkStepBindings e.staticBindings b.tsc
  obtain ⟨_,cpu,eq,ring⟩ := safe
  unfold cpuStep Uart.runCpu at eq
  rw [show Uart.instruction b.cpu (e.uartStatus b.stepNum) = some (.next t) from h] at eq
  have same : {t with external := t.external.ram} = cpu :=
    StepResult.next.inj (Option.some.inj eq)
  subst cpu
  exact ring

theorem RunEdge.preserved (hb : Booted pin w e b₀) (cfg : b.nic.cfg = b₀.nic.cfg)
    (ht : BusStep e (raiseSignal (sig k) b) t)
    (h : RunEdge w e sig k b (complete e (raiseSignal (sig k) b) t).1 o)
    (post : RunControl (complete e (raiseSignal (sig k) b) t).1) : Preserved w b t := by
  have en := entry hb
  have same := (congrArg NicState.cfg (raised_fields (sig k) b).1).trans cfg
  have device := device_frame_on ht.retire ht.ram (same.symm ▸ en.dma)
    (same.symm ▸ en.bar) (fixed_disjoint hb.1)
  exact ⟨fun p hp => (device p hp).symm.trans (h.frame p hp),post.text,post.masked⟩

def RunPrefix (I : Invariant) : Invariant := fun w e sig b₀ k b =>
  Span e sig (RunEdge w e sig) 0 b₀ k b ∧ I w e sig b₀ k b

end Kernel.Proofs.Direct
