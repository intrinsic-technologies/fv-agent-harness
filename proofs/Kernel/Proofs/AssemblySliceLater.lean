import Kernel.Proofs.AssemblySliceRoute
import Kernel.Proofs.FlowCertAssemblyResourceFirst
import Kernel.Proofs.FlowCertAssemblyResourceVisit
import Kernel.Proofs.FlowCertAssemblyPeerStart
import Kernel.Proofs.FlowCertAssemblyUserRegistration
import Kernel.Proofs.SysTransitionPidRegistered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop Route)
open RunService (Registration)
open SlotModel.SysTransition (IssuedCall PidVisit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure LaterUser (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (i : Fin 16) : Prop where
  user : User w e sig b k x i
  registered : Registration e sig b k x
  peers : PeerState i x
  resources : UserResources w x

inductive Later (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Nat → PlatformState → Prop where
  | user {k x i} : LaterUser w e sig b k x i → Later w e sig b k x
  | issued {k x i n ip} : LaterUser w e sig b k x i → traceWith e sig b k = x →
      UserRun.UserEdge w e sig b i k x (traceWith e sig b (k+1)) (obsWith e sig b k) →
      IssuedCall w e sig b k i n ip → Later w e sig b (k+1) (traceWith e sig b (k+1))
  | trap {k x y i o} : LaterUser w e sig b k x i → traceWith e sig b k = x →
      UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
      UserRun.AtTrap w sig (k+1) i y → Later w e sig b (k+1) y
  | handler {k x y z i o r} : LaterUser w e sig b k x i → traceWith e sig b k = x →
      RunNmi.UserRoundTrip i w e sig k x y z o r → Later w e sig b (k+1) y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k n : Nat} {i : Fin 16} {o r : StepObs} {ip : Addr}

abbrev Recurring := Route (Following Later)

theorem Later.route (h : Later w e sig b k x) : Recurring w e sig b k x :=
  .next (.inr h)

theorem Later.stop (h : Later w e sig b k x) : Stop w e sig b k x := by
  cases h with
  | user src => exact .user src.user
  | issued src eq _ call => exact .syscall src.user eq call
  | trap src eq tr _ fault => exact .trap src.user eq tr fault
  | handler src eq irq => exact .userNmi src.user eq irq

theorem LaterUser.through {l : Nat} (src : LaterUser w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x l y)
    (out : User w e sig b l y i) (reg : Registration e sig b l y) :
    LaterUser w e sig b l y i :=
  ⟨out,reg,src.peers.through src.user path,src.resources.user path out⟩

theorem UserResources.following {j : Nat} {up : Bool} {entry sp : Addr}
    (h : RunGuardCold.EnteredCall w e sig b j ip)
    (out : ReturnedAt w e sig b up j ip entry sp k x) (hb : Booted pin w e b) :
    UserResources w x := by
  obtain ⟨_,_,start,_,path,_⟩ := h.spans
  have src := (UserResources.first start hb).user path h.origin.user
  obtain ⟨_,_,_,_,_,_,_,land⟩ := out
  have q := land.returned.queued
  have visit := q.pid.freshReturn hb land.atPick land.start.registration
    q.runnable land.logs land.split
  exact (src.pid hb q.pid).successor hb visit

theorem afterFirst (h : Chosen FirstStop w e sig b k x) (hb : Booted pin w e b) :
    LaterUser w e sig b k x 0 :=
  ⟨h.1,h.2.registration,PeerState.first h hb,UserResources.first h hb⟩

theorem followingLater (h : Following Later w e sig b k x) (hb : Booted pin w e b) :
    Later w e sig b k x := by
  rcases h with ⟨_,_,_,_,_,entered,done⟩ | later
  · obtain ⟨u,dev⟩ := done.arrived.ready
    exact .user ⟨u,dev.registration,PeerState.following entered done hb,
      UserResources.following entered done hb⟩
  exact later

theorem LaterUser.advance (src : LaterUser w e sig b k x i) (p : Here w e sig b k x) :
    Move Recurring w e sig b k x ∨ UserRun.Remaining i e (raiseSignal (sig k) x) := by
  apply src.user.registeredMove p src.registered
  intro _ _ tr log _ _ device reg
  apply Later.route
  rcases tr.route with (cpu | fault | ⟨_,_,issued⟩) | ⟨_,_,irq⟩
  · have u := src.user.nextAt p tr (log.user src.user.cpu.ready.slot.user.cpl).1 cpu device
    exact .user (src.through (.snoc (.zero _ _) tr.edge log) u reg)
  · exact .trap src p.atIndex tr log fault
  · exact .issued src p.atIndex log (src.user.issuedAt p tr issued)
  · exact .handler src p.atIndex irq

theorem LaterUser.leave (src : LaterUser w e sig b k x i) (eq : traceWith e sig b k = x)
    (irq : RunNmi.UserRoundTrip i w e sig k x y z o r) (p : Here w e sig b (k+1) y) :
    Move Recurring w e sig b (k+1) y := by
  have cov := p.covered.mono (Nat.le_succ k)
  obtain ⟨dev,reg⟩ := src.user.system.device.roundTrip p.boot cov irq src.registered
  have u := src.user.resumeAt eq cov irq dev
  have back : Later w e sig b (k+2) z :=
    .user (src.through (irq.userSpan p src.user eq) u reg)
  exact ⟨irq.modelLeave,.inr ⟨z,r,irq.trip.leave,irq.runLeave,irq.resumeControl,
    .stopped back.route back.stop⟩⟩

theorem LaterUser.getpid (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (hb : Booted pin w e b)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k i n ip) (nr : regRax (traceWith e sig b k).cpu = 31) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (Tick w e sig b) cost (k+1) (traceWith e sig b (k+1))
        (fun l y => PidVisit w e sig b k n i ip l y ∧
          Commons w e sig b l y ∧ Registration e sig b l y) := by
  obtain ⟨cost,len,plan⟩ := call.registeredDispatch hb src.user
    (log.user src.user.cpu.ready.slot.user.cpl).1 src.registered nr
  exact ⟨cost,len,plan.map fun _ _ _ _ _ step => step.tick b⟩

end Kernel.Proofs.Direct.Assembly.Slice
