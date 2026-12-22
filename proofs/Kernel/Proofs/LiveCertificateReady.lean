import Kernel.Proofs.LiveRoundTrip
import Kernel.Proofs.PlanCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Live
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {b d c : PlatformState} {o r : StepObs}

structure Ready (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  cpu : CpuBoundary w e b
  context : Nmi.ContextAt e b
  precise : Service.Precise w b
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : b.nic.cfg.mmioBase = w.nicMmioBase

/-- Only the kernel running in the service address space may depend on
file contents. Tracked.frame still protects the file on all steps. -/
inductive FileStep (w : InitialWorld) (e : PlatformEnv) (a c : PlatformState) (o : StepObs) : Prop
  | independent : PrivateStep w e a c o → FileStep w e a c o
  | service : a.cpu.CPL = 0 → a.cpu.CR3 = c6iMetalLayout.slotPml4 0 →
      Kernel.Proofs.Checked.Platform.step e a = .next c o → FileStep w e a c o

instance {a : PlatformState} : Coe (PrivateStep w e a c o) (FileStep w e a c o) :=
  ⟨FileStep.independent⟩

structure Tracked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  safe : Ring0StepSafe e (raiseSignal (sig i) b)
  fileStep : FileStep w e (raiseSignal (sig i) b) c o
  noMmio : CpuNoMmioReads w e (raiseSignal (sig i) b)
  quiet : CpuNicQuiet o
  uart : o.uartWrites = []
  frame : Frame (Fixed w) b.cpu.external c.cpu.external
  precise : Service.Precise w c
  cfg : c.nic.cfg = b.nic.cfg
  round : Resume.Delivered b c → ∃ z r, Resume.RoundTrip w e sig i b c z o r

theorem Ready.raise (h : Ready w e b) (signal : Option AsyncSignal) :
    Ready w e (raiseSignal signal b) :=
  ⟨h.cpu.raise signal,Nmi.Context.raise h.context signal,h.precise.raise signal,
    by rw [(raised_fields signal b).1,h.dma],by rw [(raised_fields signal b).1,h.bar]⟩

theorem Ready.resume (h : Ready w e b) (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Ready w e c :=
  ⟨trip.boundary,trip.context,trip.precise,by rw [trip.cfg,h.dma],by rw [trip.cfg,h.bar]⟩

theorem Tracked.enter (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Tracked w e sig i b d o :=
  let en := trip.enter
  ⟨en.safe,en.privateStep,en.noMmio,en.quiet,en.uart,trip.fixedEnter,en.precise,
    trip.trip.enter.timing.2.2.1,fun _ => ⟨c,r,trip.trip⟩⟩

theorem Tracked.leave (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Tracked w e sig (i+1) d c r :=
  let lv := trip.leave
  ⟨lv.safe,lv.privateStep,lv.noMmio,lv.quiet,lv.uart,trip.fixedLeave,lv.precise,
    trip.trip.leave.timing.2.2.1,fun nested => (trip.trip.noNested.2 nested).elim⟩

theorem resumeMatches (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Matches (view b) (view c) :=
  let resumed := trip.trip.restore.resumes
  ⟨resumed.2.1,resumed.2.2.1,trip.registers.1,
    trip.trip.restore.frame.mono fun _ => Inputs.stable trip.boundary.world⟩

end Kernel.Proofs.Direct.Live
