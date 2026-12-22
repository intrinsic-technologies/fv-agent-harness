import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.UserRunTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.UserRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
variable {a b c d : PlatformState} {i : Fin 16} {f : Addr} {o r : StepObs} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem enteredFrame (hw : valid w) (precise : Service.Precise w b)
    (edge : Edge e sig k b d o)
    (step : BusStep e (raiseSignal (sig k) b) (RunNmi.enter (input e (raiseSignal (sig k) b)))) :
    Frame (Resume.StableByte w) b.cpu.external d.cpu.external := by
  let a := raiseSignal (sig k) b
  let t := RunNmi.enter (input e a)
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram :=
    (RunNmi.enter_frame e a).mono fun _ hit nmi => InterruptFrame.off_nic hw nmi hit
  have svc := (Service.precise (e := e) (t := t) hw (precise.raise (sig k)) cpu).1
  have eq := (PlatformStepResult.next.inj (edge.symm.trans step.retire)).1
  rw [eq,← (raised_fields (sig k) b).2.2.2.2.1]
  exact ((RunNmi.enter_frame e a).mono fun _ hp => hp.1).trans (svc.mono fun _ hp => hp.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem leavingFrame (enter : Frame (Resume.StableByte w) b.cpu.external d.cpu.external)
    (trip : Resume.RoundTrip w e sig k b d c o r) :
    Frame (Resume.StableByte w) d.cpu.external c.cpu.external :=
  fun p hp => (trip.restore.frame p hp).trans (enter p hp).symm

theorem KernelInterruption.stable (h : KernelInterruption w e sig k b c o) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  cases h with
  | enter p =>
    exact enteredFrame p.before.world p.before.precise p.trip.enter
      (RunNmi.uniform_enter p.prepared).1
  | leave p =>
    exact leavingFrame (enteredFrame p.before.world p.before.precise p.trip.enter
      (RunNmi.uniform_enter p.prepared).1) p.trip

theorem Trap.Interruption.stable (h : Trap.Interruption w e sig k b c o) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  cases h with
  | enter p =>
    exact enteredFrame p.before.world p.before.precise p.trip.enter
      (RunNmi.uniform_enter p.prepared).1
  | leave p =>
    exact leavingFrame (enteredFrame p.before.world p.before.precise p.trip.enter
      (RunNmi.uniform_enter p.prepared).1) p.trip

theorem Trap.Interruption.descriptors (h : Trap.Interruption w e sig k b c o) :
    TableFrame b c := by
  refine TableFrame.stable ?_ h.stable
  cases h with
  | enter p => exact p.before.world
  | leave p => exact p.before.world

theorem Trap.Checked.descriptors (h : Trap.Checked w e sig k b c o) : TableFrame b c :=
  h.elim Trap.Interruption.descriptors fun ⟨_,ret⟩ => .trap ret

theorem Trap.Checked.tables (path : Span e sig (Trap.Checked w e sig) k b j c) : TableFrame b c :=
  path.fold (fun _ s => TableFrame b s) (Frame.refl _) fun _ _ _ _ prev _ h =>
    prev.trans h.descriptors

theorem ReturnStep.stable (h : ReturnStep w e sig i f k b c o) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  cases h with
  | pause p => exact p.stable
  | sysret _ q =>
    rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact q.serviced.frame.mono fun _ hp => hp.2

theorem ReturnStep.descriptors (h : ReturnStep w e sig i f k b c o) : TableFrame b c := by
  have stable := h.stable
  cases h with
  | pause p => exact TableFrame.kernel (.inl p)
  | sysret pre _ => exact TableFrame.stable pre.world stable

theorem Returned.descriptors (h : Returned w b i x f c) (hw : valid w) : TableFrame b c :=
  TableFrame.stable hw h.frame

theorem ExitStep.descriptors (h : ExitStep w e sig i f k b c o) : TableFrame b c :=
  h.elim TableFrame.kernel ReturnStep.descriptors

theorem ExitStep.tables (path : Span e sig (ExitStep w e sig i f) k b j c) : TableFrame b c :=
  path.fold (fun _ s => TableFrame b s) (Frame.refl _) fun _ _ _ _ prev _ h =>
    prev.trans h.descriptors

end Kernel.Proofs.Direct.SlotModel
