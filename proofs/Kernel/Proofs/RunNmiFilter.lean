import Kernel.Proofs.RunNmiSlot
import Kernel.Proofs.IngressRunPrivate
import Kernel.Proofs.SlotModelKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {b c d x y z a : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r s v : StepObs}
variable {I : Invariant} {J : Strengthening} {rx : Rx} {t u : BusCpu}

theorem filterEnter (p : SlotModel.KernelPause w e sig k x d c o r) :
    let l := raiseSignal (sig k) x
    BusStep e l (enter (input e l)) ∧ FilterStep l (enter (input e l)) :=
  ⟨(uniform_enter p.prepared).1,FilterStep.runEntry _ _⟩

theorem filterLeave (p : SlotModel.KernelPause w e sig k x d c o r) :
    let l := raiseSignal (sig (k+1)) d
    BusStep e l (leave x.cpu (input e l)) ∧ FilterStep l (leave x.cpu (input e l)) :=
  ⟨p.returning.uniform.1,rfl,kernelLeave_log false x.cpu (input e (raiseSignal (sig (k+1)) d)),rfl,.inl rfl,.refl _,id⟩

theorem filterPending (p : SlotModel.KernelPause w e sig k x d c o r) :
    Resume.Pending c ↔ sig (k+1) = some .nmi := by
  have cleared : d.cpu.Current_Event = .No_Event :=
    congrArg (·.Current_Event) (SlotModel.stepCpu p.trip.enter (filterEnter p).1)
  have ev : c.cpu.Current_Event = (raiseSignal (sig (k+1)) d).cpu.Current_Event :=
    congrArg (·.Current_Event) p.returnCpu
  have ready : Resume.Pending c ↔ Resume.Pending (raiseSignal (sig (k+1)) d) := by
    unfold Resume.Pending
    rw [ev]
  rw [ready,Resume.pending_raised]
  have clear : ¬ Resume.Pending d := by
    unfold Resume.Pending
    rw [cleared]
    decide
  exact ⟨fun q => q.resolve_right (fun z => clear z.2),Or.inl⟩

theorem filterOther (p : SlotModel.KernelPause w e sig k x d c o r)
    (he : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w (withRx e rx) y)
    (seg : SlotModel.Segments y) (text : inText y.cpu.RIP)
    (pending : Resume.Pending x → Resume.Pending y) :
    ∃ a z s v, SlotModel.KernelPause w (withRx e rx) sig k y a z s v ∧
      (Resume.Pending c ↔ Resume.Pending z) := by
  have go : Resume.Eligible sig k y := by
    refine ⟨?_,(h.raise (sig k)).free,(h.raise (sig k)).run.movss⟩
    rw [Resume.pending_raised]
    exact ((Resume.pending_raised _ _).mp p.consumes.1).imp_right fun q => ⟨q.1,pending q.2⟩
  obtain ⟨a,z,s,v,q⟩ := slotRoundTrip (e := withRx e rx) he h seg text go
  exact ⟨a,z,s,v,⟨q.pause,h,seg,q.prepared,q.returning⟩,(filterPending p).trans q.pending.symm⟩

theorem filterStep (p : SlotModel.KernelInterruption w e sig k x c o)
    (bus : BusStep e (raiseSignal (sig k) x) t) : FilterStep (raiseSignal (sig k) x) t := by
  cases p with
  | enter h =>
    rw [RunSecurity.bus_unique bus (filterEnter h).1]
    exact (filterEnter h).2
  | leave h =>
    rw [RunSecurity.bus_unique bus (filterLeave h).1]
    exact (filterLeave h).2

theorem interruptEffects
    (ctx : Context I (Stage J) w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (p : SlotModel.KernelInterruption w e sig k x c o)
    (q : SlotModel.KernelInterruption w (withRx e rx) sig k y z s)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (next : Together c z ∨ J w e rx sig b (k+1) c z) :
    Effects (Stage J) w e rx sig b k x y t u := by
  have edge {e : PlatformEnv} {k : Nat} {x c : PlatformState} {o : StepObs}
      (h : SlotModel.KernelInterruption w e sig k x c o) : Edge e sig k x c o := by
    cases h with
    | enter h => exact h.trip.enter
    | leave h => exact h.trip.leave
  obtain ⟨lc,_⟩ := PlatformStepResult.next.inj (left.retire.symm.trans (edge p))
  obtain ⟨rz,_⟩ := PlatformStepResult.next.inj (right.retire.symm.trans (edge q))
  apply ctx.filterEffects pre left right (filterStep p left) (filterStep q right)
  exact lc.symm ▸ rz.symm ▸ next

end Kernel.Proofs.Direct.RunNmi
