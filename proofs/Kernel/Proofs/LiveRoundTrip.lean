import Kernel.Proofs.LiveRoundTripService

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b d c : PlatformState}
variable {sig : SignalSchedule} {i : Nat} {o r : StepObs}

theorem liveStable
    (en : LiveServiced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d o)
    (lv : LiveServiced w e (raiseSignal (sig (i+1)) d) (restoreCpu e sig i b d) c r) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  have save := enter_frame e (raiseSignal (sig i) b)
  rw [(raised_fields (sig i) b).2.2.2.2.1] at save
  have eq : (restoreCpu e sig i b d).external.ram = d.cpu.external :=
    (raised_fields (sig (i+1)) d).2.2.2.2.1
  refine Resume.stable_frame (b := b) (d := d) (c := c) save en.frame ?_ lv.frame
  rw [eq]
  exact Frame.refl _

theorem liveRetained
    (en : LiveServiced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d o) :
    Retained b.cpu d.cpu := by
  rw [en.cpu]
  exact (retained e b (sig i)).withRam d.cpu.external

theorem liveResumes (ctx : ContextAt e b)
    (en : LiveServiced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d o)
    (lv : LiveServiced w e (raiseSignal (sig (i+1)) d) (restoreCpu e sig i b d) c r) :
    ResumesAs b.cpu c.cpu :=
  ((liveRetained en).raise (sig (i+1))).liveResumes ctx.ss lv

variable [Kernel.Proofs.NetworkConfig]

structure LiveRoundTrip (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop where
  trip : Resume.RoundTrip w e sig i b d c o r
  eligible : Resume.Eligible sig i b
  raised : CpuBoundary w e (raiseSignal (sig i) b)
  raisedContext : ContextAt e (raiseSignal (sig i) b)
  raisedPrecise : Service.Precise w (raiseSignal (sig i) b)
  uniformEnter : Uniform e (raiseSignal (sig i) b) (deliveryCpu e sig i b)
  enter : LiveServiced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d o
  paused : Paused e b.cpu (input e d)
  raisedPause : Paused e b.cpu (input e (raiseSignal (sig (i+1)) d))
  returnPrecise : Service.Precise w (raiseSignal (sig (i+1)) d)
  uniformLeave : Uniform e (raiseSignal (sig (i+1)) d) (restoreCpu e sig i b d)
  leave : LiveServiced w e (raiseSignal (sig (i+1)) d) (restoreCpu e sig i b d) c r
  boundary : CpuBoundary w e c
  context : ContextAt e c

omit [Kernel.Proofs.NetworkConfig] in
private theorem clockDeltas (x y z : Addr) : (y - x) + (z - y) = z - x := by
  have add : (y - x) + (z - y) + x = z := by
    rw [BitVec.add_comm (y - x),BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.sub_add_cancel]
  exact (BitVec.add_sub_cancel _ x).symm.trans (congrArg (· - x) add)

namespace LiveRoundTrip

variable (h : LiveRoundTrip w e sig i b d c o r)
include h

theorem cfg : c.nic.cfg = b.nic.cfg :=
  h.trip.leave.timing.2.2.1.trans h.trip.enter.timing.2.2.1

theorem precise : Service.Precise w c := h.leave.precise

theorem cleared : d.cpu.Current_Event = .No_Event := by
  rw [h.enter.cpu]
  rfl

theorem event : c.cpu.Current_Event = (raiseSignal (sig (i+1)) d).cpu.Current_Event := by
  rw [h.leave.cpu]
  rfl

theorem pending : Resume.Pending c ↔ sig (i+1) = some .nmi := by
  have clear : ¬ Resume.Pending d := by
    unfold Resume.Pending
    rw [h.cleared]
    decide
  have eq : Resume.Pending c ↔ Resume.Pending (raiseSignal (sig (i+1)) d) := by
    unfold Resume.Pending
    rw [h.event]
  rw [eq,Resume.pending_raised]
  exact ⟨fun p => p.resolve_right (fun q => clear q.2),Or.inl⟩

theorem consumes : Resume.Consumes sig i b (i+2) c :=
  ⟨h.eligible.1,fun p => ⟨i+1,Nat.lt_succ_self _,Nat.lt_succ_self _,h.pending.mp p⟩⟩

theorem registers : c.cpu.RFLAGS = b.cpu.RFLAGS ∧ c.cpu.CS = b.cpu.CS ∧ c.cpu.SS = b.cpu.SS := by
  have reg := (liveRetained h.enter).raise (sig (i+1))
  rw [h.leave.cpu]
  exact ⟨reg.flags,reg.cs,h.paused.restore.ss.symm⟩

theorem timing : c.stepNum = b.stepNum + 2 ∧ c.tsc = tscAfter e b 2 := by
  obtain ⟨step,time,_⟩ := h.trip.enter.timing
  obtain ⟨step',time',_⟩ := h.trip.leave.timing
  constructor
  · rw [step',step]
  · rw [time',tscAfter,time,step,tscAfter,tscAfter,BitVec.add_assoc,clockDeltas]

theorem fixedEnter : Frame (Fixed w) b.cpu.external d.cpu.external := by
  rw [← (raised_fields (sig i) b).2.2.2.2.1]
  exact h.enter.fixedFrame h.raised.world
    ((enter_frame e (raiseSignal (sig i) b)).mono (fixed_outside h.raised.world))

theorem fixedLeave : Frame (Fixed w) d.cpu.external c.cpu.external := by
  rw [← (raised_fields (sig (i+1)) d).2.2.2.2.1]
  exact h.leave.fixedFrame h.raised.world (Frame.refl _)

end LiveRoundTrip

theorem liveRoundTripWitness (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (h : CpuBoundary w e b) (ctx : ContextAt e b) (ip : inText b.cpu.RIP)
    (pre : Service.Precise w b) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) (go : Resume.Eligible sig i b) :
    ∃ d c o r, LiveRoundTrip w e sig i b d c o r := by
  let a := raiseSignal (sig i) b
  have ha : CpuBoundary w e a := h.raise (sig i)
  have xa : ContextAt e a := Context.raise ctx (sig i)
  have sa : Service.Precise w a := pre.raise (sig i)
  have text : inText a.cpu.RIP := by
    unfold a
    rw [(raised_fields (sig i) b).2.2.2.2.2.1]
    exact ip
  have cfgA : a.nic.cfg = b.nic.cfg := by
    unfold a
    rw [(raised_fields (sig i) b).1]
  have u := uniform_enter ha xa go.1
  let d := (complete e a (deliveryCpu e sig i b)).1
  let o := (complete e a (deliveryCpu e sig i b)).2
  have en : LiveServiced w e a (deliveryCpu e sig i b) d o :=
    liveEnter ha sa (by rw [cfgA,dma]) (by rw [cfgA,bar]) u
  have pa : Paused e b.cpu (input e d) :=
    Paused.beforeRaise (sig i) (livePaused ha xa text en)
  let y := raiseSignal (sig (i+1)) d
  have py : Paused e b.cpu (input e y) := pa.raise (sig (i+1))
  have sy : Service.Precise w y := en.precise.raise (sig (i+1))
  have cfgY : y.nic.cfg = b.nic.cfg := by
    unfold y
    rw [(raised_fields (sig (i+1)) d).1,en.cfg,cfgA]
  have v := uniform_leave py he
  let c := (complete e y (restoreCpu e sig i b d)).1
  let r := (complete e y (restoreCpu e sig i b d)).2
  have lv : LiveServiced w e y (restoreCpu e sig i b d) c r :=
    liveLeave hw py sy (by rw [cfgY,dma]) (by rw [cfgY,bar]) v
  have im : Immutable y.cpu.external := by
    unfold y
    rw [(raised_fields (sig (i+1)) d).2.2.2.2.1]
    exact en.immutable hw (enterImmutable ha)
  obtain ⟨bound,after⟩ := liveBoundary hw py lv im
  refine ⟨d,c,o,r,?_,go,ha,xa,sa,u,en,pa,py,sy,v,lv,bound,after⟩
  exact ⟨en.exactStep,⟨h.free,pa.block⟩,
    ⟨en.quiet,en.uart,en.noMmio,enter_stores a.cpu u.1 (enter_bus e a),
      pa.restore.sp,pa.rip,pa.restore.saved.spec⟩,lv.exactStep,
    ⟨leave_stores v.1 rfl,lv.quiet,lv.uart,lv.noMmio,bound.free,
      liveResumes ctx en lv,lv.tail,liveStable en lv⟩⟩

end Kernel.Proofs.Direct.Nmi
