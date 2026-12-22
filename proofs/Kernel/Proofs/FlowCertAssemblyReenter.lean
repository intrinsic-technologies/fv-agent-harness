import Kernel.Proofs.AssemblySliceLoop
import Kernel.Proofs.HighCopyQuietTick
import Kernel.Proofs.NicAdminMacSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (successor VisitStep)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {o : StepObs} {i : Fin 16} {ip entry sp : Addr}

theorem QuietTick.ofVisit (env : EnvValid c6iMetalLayout e)
    (edge : Edge e sig k x y o)
    (step : Direct.Schedule.Logged e sig (VisitStep w e sig i) k x y o) (b : PlatformState) :
    QuietTick w e sig b k x y o :=
  ⟨⟨VisitStep.loggedTick step b,KeyHandoff.GuardCheck.visit step env edge⟩,
    NicAdmin.Mac.visiting env step.1⟩

theorem LaterUser.reenterReplay (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j)
      (traceWith e sig b (j+1)) (obsWith e sig b j))
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (peer : FreshPeer i (traceWith e sig b j) entry sp) :
    ∃ cost, (cost = 442 ∨ cost = 455) ∧
      Resume.PlanCost e sig (QuietTick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (Reentered w e sig b j n i ip entry sp) := by
  obtain ⟨cost,len,dispatch⟩ := call.registeredDispatch p.boot src.user
    (log.user src.user.cpu.ready.slot.user.cpl).1 src.registered nr
  refine ⟨cost+240,by omega,?_⟩
  apply (dispatch.history.map (Q := QuietTick w e sig b) (fun _ _ _ _ _ step =>
    ⟨⟨step.tick b,KeyHandoff.GuardCheck.pid step⟩,step.beforeStore,
      (RunService.QuietCpu.dispatch step.dispatch).empty⟩)).bind (m := 240)
  rintro t z ⟨early,_,pick,common,reg⟩
  have q := pick.queued
  have run := q.runWord peer.run
  have plan := SlotModel.Schedule.switchWithImage (sig := sig) (k := t) p.boot.2.1
    q.selected q.answer.toAtSchedule q.currentWord (q.owner.trans peer.owned) run
    pick.conditions.mxcsr (q.successorContext peer.context).1 peer.ipLow peer.spLow
  apply (plan.history.map (Q := QuietTick w e sig b)
    (fun _ _ _ _ edge step => QuietTick.ofVisit p.boot.2.1 edge step b)).weaken
  rintro l y ⟨logs,_,split,saved⟩
  have out := pick.freshReturn p.boot common reg run logs split
  have first := early.map (Q := Tick w e sig b) (fun _ _ _ _ _ step => step.tick b)
  have late := logs.map (Q := Tick w e sig b)
    (fun _ _ _ _ _ step => SlotModel.Schedule.VisitStep.loggedTick step b)
  have peers := (src.peers.pick src.user pick).fresh out saved (q.successorContext peer.context).1
  have next : LaterUser w e sig b l y (successor i) :=
    ⟨out.user,out.registration,peers,(src.resources.pid p.boot pick).successor p.boot out⟩
  have edges := (first.trans late).map (Q := RunEdge w e sig) (fun _ _ _ _ _ tick => tick.step)
  have atY := out.user.cpu.sinceBoot p.boot (p.inv.1.trans edges)
  have back : Here w e sig b l y :=
    ⟨p.boot,atY.covered,atY.atIndex,⟨atY.inv.1,.stop (.user out.user)⟩,atY.intact,atY.cfg⟩
  exact ⟨t,z,pick,out,saved,back,next,.user next⟩

end Kernel.Proofs.Direct.Assembly.Slice
