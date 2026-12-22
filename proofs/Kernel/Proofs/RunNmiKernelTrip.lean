import Kernel.Proofs.RunNmiKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {a b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {i : Nat} {o r : StepObs} {n : Bool}

def restoreCpu (n : Bool) (e : PlatformEnv) (sig : SignalSchedule) (i : Nat)
    (b d : PlatformState) : BusCpu :=
  kernelLeave n b.cpu (input e (raiseSignal (sig (i+1)) d))

structure KernelTrip (n : Bool) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop extends KernelRestored n b c where
  trip : Resume.RoundTrip w e sig i b d c o r
  prepared : Prepared (bindAt e (raiseSignal (sig i) b)) (input e (raiseSignal (sig i) b))
  returning : let y := raiseSignal (sig (i+1)) d
              KernelReturn n (bindAt e y) b.cpu (input e y)
  enter : Nmi.LiveServiced w e (raiseSignal (sig i) b) (deliveryCpu e sig i b) d o
  leave : Nmi.LiveServiced w e (raiseSignal (sig (i+1)) d) (restoreCpu n e sig i b d) c r
  trackedEnter : Live.Tracked w e sig i b d o
  trackedLeave : Live.Tracked w e sig (i+1) d c r
  pending : Resume.Pending c ↔ sig (i+1) = some .nmi
  consumes : Resume.Consumes sig i b (i+2) c

namespace KernelTrip

theorem uniformEnter (h : KernelTrip n w e sig i b d c o r) :
    Uniform e (raiseSignal (sig i) b) (deliveryCpu e sig i b) :=
  uniform_enter h.prepared

theorem uniformLeave (h : KernelTrip n w e sig i b d c o r) :
    Uniform e (raiseSignal (sig (i+1)) d) (restoreCpu n e sig i b d) :=
  KernelReturn.uniform h.returning

theorem enterReplays (h : KernelTrip n w e sig i b d c o r) :
    MacLog.Replays e (raiseSignal (sig i) b) :=
  MacLog.Replays.pushes h.uniformEnter.1 _ (enter_bus e _)

theorem leaveReplays (h : KernelTrip n w e sig i b d c o r) :
    MacLog.Replays e (raiseSignal (sig (i+1)) d) :=
  MacLog.Replays.unchanged h.uniformLeave.1 (kernelLeave_bus _ _ _)

theorem cfg (h : KernelTrip n w e sig i b d c o r) : c.nic.cfg = b.nic.cfg :=
  h.trip.leave.timing.2.2.1.trans h.trip.enter.timing.2.2.1

theorem event (h : KernelTrip n w e sig i b d c o r) :
    c.cpu.Current_Event = .No_Event ∨ c.cpu.Current_Event = .Interrupt_Event ∨
    c.cpu.Current_Event = .NMI_Event := by
  have clear : d.cpu.Current_Event = .No_Event := by rw [h.enter.cpu]; rfl
  have eq : c.cpu.Current_Event = (raiseSignal (sig (i+1)) d).cpu.Current_Event := by
    rw [h.leave.cpu]
    cases n <;> rfl
  rw [eq]
  rcases sig (i+1) with _ | (_ | _)
  · exact .inl clear
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

end KernelTrip

theorem kernelTrip (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (h : Source e (raiseSignal (sig i) b)) (g : KernelEntry n b)
    (pre : Service.Precise w b) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) (go : Resume.Eligible sig i b) :
    ∃ d c o r, KernelTrip n w e sig i b d c o r := by
  let a := raiseSignal (sig i) b
  let d := (complete e a (deliveryCpu e sig i b)).1
  let o := (complete e a (deliveryCpu e sig i b)).2
  have ar : Arrival w e sig i b d o := arrival hw h pre
  have en : Nmi.LiveServiced w e a (deliveryCpu e sig i b) d o := liveEnter hw h pre dma bar g.cs
  let y := raiseSignal (sig (i+1)) d
  let t := restoreCpu n e sig i b d
  let c := (complete e y t).1
  let r := (complete e y t).2
  have back : KernelReturn n (bindAt e y) b.cpu (input e y) := ar.kernelReturn he g
  have u : Uniform e y t := back.uniform
  have bus : t.external = (input e y).external := kernelLeave_bus _ _ _
  have free : t.Event_Blocked.NMI_BLOCKED = false := by cases n <;> rfl
  have priv : t.CPL = 0 := by cases n <;> rfl
  have lv : Nmi.LiveServiced w e y t c r :=
    ar.service dma bar u (.inl priv) bus (kernelLeave_log n b.cpu (input e y))
  have res := kernelRestored g (ar.saved.raise (sig (i+1))) lv
  have trip := ar.trip u lv bus free res.resumes
  have event : c.cpu.Current_Event = y.cpu.Current_Event := by
    rw [lv.cpu]
    cases n <;> rfl
  have pending := ar.pending event
  exact ⟨d,c,o,r,res,trip,h.prepared,back,en,lv,trackedEnter hw trip en,trackedLeave hw trip lv bus,
    pending,⟨go.1,fun p => ⟨i+1,Nat.lt_succ_self _,Nat.lt_succ_self _,pending.mp p⟩⟩⟩

end Kernel.Proofs.Direct.RunNmi
