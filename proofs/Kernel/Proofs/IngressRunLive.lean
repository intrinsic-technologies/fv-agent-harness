import Kernel.Proofs.IngressRunStages
import Kernel.Proofs.LiveSampleWitness

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b c d x y : PlatformState} {i k : Nat} {o r : StepObs} {t u : BusCpu}
  {pc : Addr} {op : Form} {m : Ram} {I : Invariant} {J : Strengthening}

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivateBacked.write (h : PrivateBacked m) (z : Write) : PrivateBacked (z.ram m) := by
  cases z with
  | none => exact h
  | store a v => exact fun p hp => memStore_isSome m a v p (h p hp)

structure Replayable (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x c : PlatformState) (_o : StepObs) : Prop where
  ip : inText x.cpu.RIP
  masked : interruptFlag x.cpu = 0
  fixed : Frame (Fixed w) x.cpu.external c.cpu.external
  issue : ∃ t, InterruptReplay.Uniform e (raiseSignal (sig k) x) t ∧
    (PrivateBacked x.cpu.external → PrivateBacked t.external.ram)

namespace Replayable

theorem ordinary (site : Site pc op) (h : Live.Witness w e sig pc op k x c o) :
    Replayable w e sig k x c o := by
  obtain ⟨t,step,_⟩ := h.issued
  refine ⟨h.ip.symm ▸ site.bytes.1,h.ready.cpu.masked,h.tracked.frame,t,step.uniform,?_⟩
  intro backed
  rw [step.ram,(raised_fields (sig k) x).2.2.2.2.1]
  exact backed.write _

theorem enter (trip : Nmi.LiveRoundTrip w e sig k x d c o r) :
    Replayable w e sig k x d o := by
  refine ⟨trip.paused.restore.text,?_,trip.fixedEnter,_,trip.uniformEnter,?_⟩
  · have mask := trip.raised.masked
    unfold interruptFlag at mask ⊢
    rw [show (raiseSignal (sig k) x).cpu.RFLAGS = x.cpu.RFLAGS from
      congrArg View.flags (view_raise (sig k) x)] at mask
    exact mask
  · intro backed
    have before : PrivateBacked (raiseSignal (sig k) x).cpu.external := by
      rw [(raised_fields (sig k) x).2.2.2.2.1]
      exact backed
    unfold Nmi.deliveryCpu
    rw [Nmi.enter_bus]
    exact before.pushed _ _

theorem leave (trip : Nmi.LiveRoundTrip w e sig k x d c o r) :
    Replayable w e sig (k+1) d c r := by
  refine ⟨?_,trip.paused.masked,trip.fixedLeave,_,trip.uniformLeave,?_⟩
  · rw [show d.cpu.RIP = 0x207290 from trip.paused.rip]
    exact ⟨by decide,by decide⟩
  · intro backed
    change PrivateBacked (raiseSignal (sig (k+1)) d).cpu.external
    rw [(raised_fields (sig (k+1)) d).2.2.2.2.1]
    exact backed

omit [Kernel.Proofs.NetworkConfig] in
theorem retired (h : Replayable w e sig k x c o) (pre : PrivateBacked x.cpu.external)
    (step : BusStep e (raiseSignal (sig k) x) t) :
    InterruptReplay.Uniform e (raiseSignal (sig k) x) t ∧ PrivateBacked t.external.ram := by
  obtain ⟨v,hv,hb⟩ := h.issue
  have eq := RunSecurity.bus_unique hv.1 step
  subst v
  exact ⟨hv,hb pre⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem preserve (h : Replayable w e sig k x c o) (pre : PrivateBacked x.cpu.external)
    (edge : Edge e sig k x c o) : PrivateBacked c.cpu.external := by
  obtain ⟨_,step,rfl,rfl⟩ := retired_iff.mp edge
  exact (h.retired pre step).2.complete step

end Replayable

theorem Context.liveEffects (h : Context I (Stage J) w e rx sig b k x y)
    (same : Together x y) (pre : PrivateBacked x.cpu.external)
    (chk : Replayable w e sig k x c o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage J) w e rx sig b k x y t u := by
  obtain ⟨step,back⟩ := chk.retired pre left
  exact h.stageUniform same step right back

end Kernel.Proofs.Direct.RunIngress
