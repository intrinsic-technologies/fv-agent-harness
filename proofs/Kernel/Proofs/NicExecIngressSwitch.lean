import Kernel.Proofs.NicExecIngressPause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable Assembly Assembly.Slice
open RunGuardCold (FirstStop adminPath)
open SlotModel.SysTransition (IssuedCall PidVisit PidFresh)
open SlotModel.Schedule (successor)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y z a : PlatformState} {k j l m n : Nat} {i : Fin 16} {entry sp ip : Addr}
  {o r : StepObs} {up : Bool}

def NextVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (entry sp : Addr) (j : Nat) : Resume.Post := fun l y =>
  ∃ ip cost t z, IssuedCall w e sig b j i 3 ip ∧ regRax (traceWith e sig b j).cpu = 31 ∧
    (cost = 202 ∨ cost = 215) ∧ j+1+cost ≤ t ∧ t+240 ≤ l ∧
    PidVisit w e sig b j 3 i ip t z ∧ PidFresh w e sig b j i entry sp t z l y ∧
    FxState.ValidSlot y.cpu.external i ∧ Here w e sig b l y ∧
    User w e sig b l y (successor i) ∧ RunService.Registration e sig b l y

theorem comparedSwitch (src : User w e sig b j (traceWith e sig b j) i)
    (registered : RunService.Registration e sig b j (traceWith e sig b j))
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j)
      (traceWith e sig b (j+1)) (obsWith e sig b j))
    (call : IssuedCall w e sig b j i 3 ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (peer : FreshPeer i (traceWith e sig b j) entry sp) :
    ∃ cost, (cost = 442 ∨ cost = 455) ∧
      Resume.PlanCost e sig (Compared w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (NextVisit w e sig b i entry sp j) := by
  obtain ⟨cost,len,dispatch⟩ := call.registeredDispatch p.boot src
    (log.user src.cpu.ready.slot.user.cpl).1 registered nr
  refine ⟨cost+240,by omega,?_⟩
  apply (dispatch.history.map (Q := Compared w e sig b) (fun _ _ _ _ _ step => by
    exact Compared.replay (fun ctx pre => ctx.dispatchTick pre step.dispatch)
      step.dispatch.replays)).bind (m := 240)
  rintro t z ⟨early,lo,pick,common,reg⟩
  have q := pick.queued
  have run := q.runWord peer.run
  have plan := SlotModel.Schedule.switchWithImage (sig := sig) (k := t) p.boot.2.1
    q.selected q.answer.toAtSchedule q.currentWord (q.owner.trans peer.owned) run
    pick.conditions.mxcsr (q.successorContext peer.context).1 peer.ipLow peer.spLow
  apply (plan.history.map (Q := Compared w e sig b) (fun _ _ _ _ _ step => by
    have visit := step.1.1
    exact Compared.replay (fun ctx pre => ctx.visitTick pre visit)
      (visit.elim (fun ch => ch.check.replays p.boot.2.1) (fun fr => fr.checked.replays)))).weaken
  rintro l y ⟨logs,hi,split,saved⟩
  have out := pick.freshReturn p.boot common reg run logs split
  have start := early.map (Q := Tick w e sig b) (fun _ _ _ _ _ step => step.tick b)
  have late := logs.map (Q := Tick w e sig b)
    (fun _ _ _ _ _ step => SlotModel.Schedule.VisitStep.loggedTick step b)
  have edges := (start.trans late).map (Q := RunEdge w e sig) (fun _ _ _ _ _ tick => tick.step)
  have atY := out.user.cpu.sinceBoot p.boot (p.inv.1.trans edges)
  have back : Here w e sig b l y :=
    ⟨p.boot,atY.covered,atY.atIndex,⟨atY.inv.1,.stop (.user out.user)⟩,atY.intact,atY.cfg⟩
  exact ⟨ip,cost,t,z,call,nr,len,lo,hi,pick,out,saved,back,out.user,out.registration⟩

end Kernel.Proofs.Direct.RunIngress
