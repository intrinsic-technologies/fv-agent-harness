import Kernel.Proofs.AssemblySliceRepeat
import Kernel.Proofs.AssemblySliceLoopFx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall PidVisit PidFresh slotNum)
open SlotModel.Schedule (owner successor)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j n : Nat} {i : Fin 16} {ip entry sp : Addr}

structure FreshPeer (i : Fin 16) (x : PlatformState) (entry sp : Addr) : Prop where
  owned : owner x.cpu.external = (slotNum i).setWidth 32
  run : ProcessRun.field x (successor i) ProcessRun.lm.procStateOff = 1
  context : RoleLoader.Context x.cpu.external (successor i) entry sp
  ipLow : entry.toNat < 2^47
  spLow : sp.toNat < 2^47

def Reentered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j n : Nat) (i : Fin 16) (ip entry sp : Addr) : Resume.Post := fun l y =>
  ∃ t z, PidVisit w e sig b j n i ip t z ∧ PidFresh w e sig b j i entry sp t z l y ∧
    FxState.ValidSlot y.cpu.external i ∧
    Here w e sig b l y ∧ LaterUser w e sig b l y (successor i) ∧ Later w e sig b l y

theorem LaterUser.reenter (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j)
      (traceWith e sig b (j+1)) (obsWith e sig b j))
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (peer : FreshPeer i (traceWith e sig b j) entry sp) :
    ∃ cost, (cost = 442 ∨ cost = 455) ∧
      Resume.PlanCost e sig (Tick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (Reentered w e sig b j n i ip entry sp) := by
  obtain ⟨cost,len,dispatch⟩ := src.getpid p.boot log call nr
  refine ⟨cost+240,by omega,?_⟩
  apply dispatch.history.bind (m := 240)
  rintro t z ⟨early,_,pick,common,reg⟩
  have q := pick.queued
  have run := q.runWord peer.run
  have plan := SlotModel.Schedule.switchWithImage (sig := sig) (k := t) p.boot.2.1
    q.selected q.answer.toAtSchedule q.currentWord (q.owner.trans peer.owned) run
    pick.conditions.mxcsr (q.successorContext peer.context).1 peer.ipLow peer.spLow
  apply (plan.history.map (Q := Tick w e sig b)
    (fun _ _ _ _ _ step => SlotModel.Schedule.VisitStep.loggedTick step b)).weaken
  rintro l y ⟨logs,_,split,saved⟩
  have out := pick.freshReturn p.boot common reg run logs split
  have late := logs.map (Q := Tick w e sig b)
    (fun _ _ _ _ _ step => SlotModel.Schedule.VisitStep.loggedTick step b)
  have peers := (src.peers.pick src.user pick).fresh out saved (q.successorContext peer.context).1
  have next : LaterUser w e sig b l y (successor i) :=
    ⟨out.user,out.registration,peers,(src.resources.pid p.boot pick).successor p.boot out⟩
  have edges := (early.trans late).map (Q := RunEdge w e sig) (fun _ _ _ _ _ tick => tick.step)
  have atY := out.user.cpu.sinceBoot p.boot (p.inv.1.trans edges)
  have back : Here w e sig b l y :=
    ⟨p.boot,atY.covered,atY.atIndex,⟨atY.inv.1,.stop (.user out.user)⟩,atY.intact,atY.cfg⟩
  exact ⟨t,z,pick,out,saved,back,next,.user next⟩

theorem reentryMove
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (loop : ∃ cost, (cost = 442 ∨ cost = 455) ∧
      Resume.PlanCost e sig (Tick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (Reentered w e sig b j n i ip entry sp)) :
    Move Recurring w e sig b (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨_,sz,plan⟩ := loop
  apply Move.plan p plan (by omega) (fun _ _ _ _ _ tick => tick)
  rintro l y _ _ ⟨_,_,_,visit,_,_,_,back⟩
  exact ⟨visit.control,back.stop,back.route⟩

end Kernel.Proofs.Direct.Assembly.Slice
