import Kernel.Proofs.IngressRunWipe
import Kernel.Proofs.IngressRunAttempt
import Kernel.Proofs.IngressRunPhase
import Kernel.Proofs.IngressRunLaunchCut
import Kernel.Proofs.RunNmiLocal
import Kernel.Proofs.UserRunBind

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b : PlatformState} {k : Nat} {I : Invariant} {t u : BusCpu}

theorem Context.retireCut (ctx : Context (RunPrefix I) FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (cut : RunNmi.Cut w e sig b k x)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  have he := ctx.left.initial.2.1
  have cur := ctx.left.boundary
  have edge : Edge e sig k x _ _ := left.retire
  cases cut with
  | paging early =>
    have path := RunCold.nextPath cur.boot (RunCold.plan cur.boot sig) RunCold.Finish.text
      (k := k) (fun j le done => early j le (RunCold.exitOfDone done))
    exact ctx.earlyEffects ⟨Span.map path fun _ _ _ _ _ step => step.cold.rx⟩ left right
  | wipe ready cursor atWipe =>
    exact ctx.wipeEffects pre (atWipe.checked (EntryRestore.Rep.Wipe.plan he ready cursor) cur edge)
      left right
  | switchRoot h state atSwitch =>
    exact ctx.switchEffects pre (atSwitch.checked (Schedule.switch_plan (SlotModel.kernelHandler he)
      h.ready state h.pc h.src h.target h.stack h.word h.low) cur edge) left right
  | trapRoot h back seg atSwitch =>
    exact ctx.trapSwitchEffects pre (atSwitch.checked
      (Schedule.trap_switch_plan (SlotModel.Trap.handler he)
        h.ready back seg h.pc h.src h.target h.stack h.word h.low) cur edge) left right
  | launch h le before =>
    exact ctx.launchCut pre ⟨h.scheduled.state,le,fun j _ hi done =>
      before j (Nat.lt_succ_of_le hi) done.launch.first.1⟩ h.scheduled h.pc h.r12 h.tf h.rsp
      h.rd h.ctx h.ipLow h.spLow h.root h.cur left right
  | kernel h entry go =>
    obtain ⟨_,_,_,_,trip⟩ := RunNmi.kernelTrip h.world he
      (RunNmi.kernelSource h entry (cur.intact.text h.core.priv) go) entry h.precise h.dma h.bar go
    exact ctx.splitFilter left right fun normal =>
      RunNmi.Prepared.entryEffects trip.prepared ctx (normal.elim And.left And.left) pre left right
  | userNmi src take =>
    exact ((src.interrupt ctx.leftAt take).checked.ingress ctx pre).2 _ _ left right
  | user src decode =>
    exact ((UserRun.userAvailable src cur decode).checked.ingress ctx pre).2 _ _ left right

end Kernel.Proofs.Direct.RunIngress
