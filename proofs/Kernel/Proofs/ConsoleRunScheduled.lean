import Kernel.Proofs.ConsoleRunLive
import Kernel.Proofs.LiveSamplePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j k : Nat} {b a d c : PlatformState} {o r : StepObs} {op : Op}
  {s t : BusCpu} {P : Check} {R : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem Op.At.text (h : op.At s) : inText s.RIP := by
  cases op with
  | setup _ _ =>
    obtain ⟨_,enc,_⟩ := Setup.encoding h.1
    exact enc.1
  | send =>
    rw [show s.RIP = KernelLinkMap.pinned.uartTxWritePc from h.1]
    unfold inText
    decide
  | poll =>
    rw [show s.RIP = KernelLinkMap.pinned.uartStatusPollPc from h.1]
    unfold inText
    decide

omit [Kernel.Proofs.NetworkConfig] in
theorem Op.At.keep (h : op.At s) (pc : t.RIP = s.RIP) (regs : t.GPR = s.GPR) :
    op.At t := by
  have base : (project t).reg 13 = (project s).reg 13 :=
    congrArg (fun g => g[gprIndex 13]) regs
  cases op with
  | setup _ _ => exact ⟨pc.symm ▸ h.1,base.trans h.2⟩
  | send => exact ⟨pc.trans h.1,base.trans h.2⟩
  | poll => exact ⟨pc.trans h.1,(congrArg (fun g => g[2]) regs).trans h.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Mapped.keep (h : Mapped s) (hw : valid w) (root : t.CR3 = s.CR3)
    (mem : Frame (Resume.StableByte w) s.external.ram t.external.ram) : Mapped t := by
  have table : Frame BootPT.area s.external.ram t.external.ram :=
    mem.mono fun _ hp => Inputs.stable hw (Inputs.tables hp)
  have m := h.alternate t.external table (mem.mono (uart_stable hw))
  exact ⟨root.trans h.root,m.boot,m.slots,m.page⟩

inductive Pause (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Nat → PlatformState → PlatformState → StepObs → Prop
  | enter {k : Nat} {a d c : PlatformState} {o r : StepObs} : Live.Ready w e a → Nmi.LiveRoundTrip w e sig k a d c o r →
      Pause w e sig k a d o
  | leave {k : Nat} {a d c : PlatformState} {o r : StepObs} : Live.Ready w e a → Nmi.LiveRoundTrip w e sig k a d c o r →
      Pause w e sig (k+1) d c r

theorem Pause.tracked (h : Pause w e sig k a c o) : Live.Tracked w e sig k a c o := by
  cases h with
  | enter _ trip => exact .enter trip
  | leave _ trip => exact .leave trip

theorem Pause.ring (h : Pause w e sig k a c o) : a.cpu.CPL = 0 := by
  cases h with
  | enter pre _ => exact pre.cpu.core.priv
  | leave _ trip =>
    letI : Bindings := mkStepBindings e.staticBindings 0
    exact (trip.paused.cpu 0).armed.model.priv

theorem Pause.staging (h : Pause w e sig k a c o) :
    StagingStep e (raiseSignal (sig k) a) c o := by
  cases h with
  | enter pre trip =>
    have ready := pre.raise (sig k)
    exact StagingStep.ofUniform pre.cpu.world ready.dma ready.bar
      trip.uniformEnter trip.enter.exactStep
  | @leave i b _ _ _ _ pre trip =>
    have cfg : (raiseSignal (sig (i+1)) a).nic.cfg = b.nic.cfg := by
      rw [(raised_fields (sig (i+1)) a).1,trip.trip.enter.timing.2.2.1]
    exact StagingStep.ofUniform pre.cpu.world (by rw [cfg,pre.dma]) (by rw [cfg,pre.bar])
      trip.uniformLeave trip.leave.exactStep

structure Delayed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (k : Nat) (a : PlatformState) : Prop where
  path : Span e sig (Pause w e sig) i b k a
  ready : Live.Ready w e a
  map : Mapped (input e a)
  matchView : Matches (view b) (view a)
  stable : Frame (Resume.StableByte w) b.cpu.external a.cpu.external

theorem Delayed.resume (h : Delayed w e sig i b k a)
    (trip : Nmi.LiveRoundTrip w e sig k a d c o r) :
    Delayed w e sig i b (k+2) c := by
  have sys : SystemRegistersEq a.cpu c.cpu :=
    trip.trip.restore.resumes.2.2.2.2.2.2.2.2.2.2.2
  have keep := trip.trip.restore.frame
  exact ⟨(h.path.snoc trip.trip.enter (.enter h.ready trip)).snoc trip.trip.leave
    (.leave h.ready trip),h.ready.resume trip,h.map.keep h.ready.cpu.world sys.2.1 keep,
    h.matchView.trans (Live.resumeMatches trip),h.stable.trans keep⟩

theorem Delayed.raised (h : Delayed w e sig i b k a) (site : op.At (input e b)) :
    op.At (input e (raiseSignal (sig k) a)) ∧ Mapped (input e (raiseSignal (sig k) a)) := by
  have atA : op.At (input e a) := site.keep h.matchView.pc h.matchView.regs
  generalize sig k = signal
  rcases signal with _ | (_ | _) <;> exact ⟨atA.keep rfl rfl,h.map.keep h.ready.cpu.world rfl (.refl _)⟩

theorem scheduled (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (map : Mapped (input e b)) (site : op.At (input e b))
    (pause : ∀ {k a c o}, Pause w e sig k a c o → P k a c o)
    (step : ∀ {k a c o}, Delayed w e sig i b k a →
      Serviced op w e (raiseSignal (sig k) a) c o → P k a c o ∧ R (k+1) c) :
    Resume.PlanCost e sig P 1 i b R := by
  refine Live.single (G := Resume.Eligible sig) (I := Delayed w e sig i b)
    ⟨.zero _ _,pre,map,.refl _,.refl _⟩ ?_ ?_
  · intro k a _ _ h blocked
    have raised := h.ready.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨atSite,mapped⟩ := h.raised site
    obtain ⟨c,o,svc⟩ := retire atSite raised clear mapped
    obtain ⟨check,post⟩ := step h svc
    exact ⟨c,o,svc.step,check,post,fun p => svc.pending.symm.trans p⟩
  · intro k a _ _ h go
    have ha := h.ready
    have ip : a.cpu.RIP = b.cpu.RIP := h.matchView.pc
    have text : inText a.cpu.RIP := ip.symm ▸ (show inText b.cpu.RIP from site.text)
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context text
      ha.precise ha.dma ha.bar go
    exact ⟨_,c,trip.trip.detour (pause (.enter ha trip)) (pause (.leave ha trip)),
      h.resume trip,trip.consumes⟩

end Kernel.Proofs.Direct.Console
