import Kernel.Proofs.AssemblySliceReentry
import Kernel.Proofs.KeyHandoffInteriorRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (Completed InstalledAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {source e : PlatformEnv} {sig : SignalSchedule}
  {b start x y : PlatformState} {i j k l : Nat} {slot : Fin 16} {o : StepObs}

theorem pauseGuards (path : RunNmi.UserPauses slot w e sig i x k y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : x.nic.cfg.mmioBase = w.nicMmioBase) :
    Span e sig (GuardCheck e sig) i x k y := by
  induction path with
  | nil => exact .zero _ _
  | cons p _ ih =>
    have cfg := p.trip.leave.timing.2.2.1.trans p.trip.enter.timing.2.2.1
    have both := p.trip.detour (P := GuardCheck e sig)
      (nmi_arrival p.arrival dma bar) (nmi_user_leave p dma bar)
    exact both.span.trans (ih (cfg.symm ▸ dma) (cfg.symm ▸ bar))

theorem instructionGuard (cur : Here w e sig b k x) (slotAt : UserState.OnSlot slot x)
    (tr : UserRun.Transition w e sig b k x slot y o) :
    GuardCheck e sig k x y o := by
  obtain ⟨t,step,eq⟩ := tr.retirement
  have out := user_at step (UserRun.at_prefix cur) slotAt
  have state : y = (complete e (raiseSignal (sig k) x) t).1 := congrArg Prod.fst eq
  subst y
  exact out

def Visit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) : Prop :=
  ∃ i, Entry w e sig b i ∧ Span e sig (GuardCheck e sig) i (traceWith e sig b i)
    l (traceWith e sig b l)

theorem visit (done : Completed w e source sig b start l)
    (install : ∀ i, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i → InstalledAt w e sig b i) :
    Visit w e sig b l := by
  obtain ⟨i,m,j,_,_,_,first,_,req,_,_,_,out,_⟩ := done
  obtain ⟨_,chosen,key⟩ := install i first
  have beginAt := req.call.trace.start
  have boot := Direct.entry beginAt.boot
  have before := pauseGuards req.load.before (beginAt.cfg.symm ▸ boot.dma)
    (beginAt.cfg.symm ▸ boot.bar)
  obtain ⟨u,here,_,_⟩ := req.load.before.registeredSpan beginAt chosen.1 chosen.2.registration
  have loaded := before.snoc req.load.edge.edge
    (instructionGuard here u.cpu.ready.slot req.load.edge)
  have cfg := req.load.edge.edge.timing.2.2.1.trans here.cfg
  have after := pauseGuards req.pauses (cfg.symm ▸ boot.dma) (cfg.symm ▸ boot.bar)
  have issue := (req.call.trace.cuts j req.call.le (Nat.le_succ _)).1
  have issued := (loaded.trans after).snoc req.call.step.edge
    (instructionGuard issue req.call.caller.cpu.ready.slot req.call.step)
  obtain ⟨_,_,pick,fresh,_⟩ := out.reentered first req.call
  have pid := pick.history.map (Q := GuardCheck e sig)
    (fun _ _ _ _ _ step => GuardCheck.pid step)
  have restore := fresh.logs.map (Q := GuardCheck e sig)
    (fun _ _ _ _ edge step => GuardCheck.visit step beginAt.boot.2.1 edge)
  exact ⟨i,key,(issued.trans pid).trans restore⟩

end Kernel.Proofs.Direct.KeyHandoff
