import Kernel.Proofs.AssemblyPhysicalPassive
import Kernel.Proofs.AssemblyPhysicalRoute
import Kernel.Proofs.FlowCertAssemblyStrongJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
open DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k t : Nat} {V Z : Resume.Post}

theorem PhysicalPlan.after (head : PhysicalPlan H w e sig b Z t x)
    (next : ∀ {l y}, Z l y → PhysicalPlan H w e sig b V l y) :
    PhysicalPlan H w e sig b V t x := by
  obtain ⟨n,pos,path⟩ := head
  have tail : ∀ {l y}, Z l y → ∃ m, Resume.PlanCost e sig (PhysicalTick H w e sig b) m l y V := by
    intro l y out
    obtain ⟨m,_,plan⟩ := next out
    exact ⟨m,plan⟩
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable path tail
  exact ⟨n+m,by omega,plan⟩

def Arrived (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Resume.Post := fun l y =>
  VisitAt w e sig b (familyPoll w e sig b) l y ∧ Transfer (traceWith e sig b) k l

def Scanned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Resume.Post := fun l y =>
  ScanStop w e sig b l y ∧ Transfer (traceWith e sig b) k l

structure AtCut (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k l : Nat) (y : PlatformState) : Prop where
  boot : Booted pin w e b
  order : k ≤ l
  actual : traceWith e sig b l = y
  covered : CoveredPrefix e sig b l
  balance : Ledger w e sig b l
  clock : ClockCut e sig b l y
  pid : PidCut (traceWith e sig b) l
  held : Retained w (traceWith e sig b) (obsWith e sig b) l
  extra : (∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3) → H w e sig b l y

theorem PhysicalEntry.cut {v : Fin 16} (ent : PhysicalEntry H w e sig b k v)
    {l y} (path : Span e sig (PhysicalTick H w e sig b) (k+1) (traceWith e sig b (k+1)) l y) :
    AtCut H w e sig b k l y := by
  have init : AtCut H w e sig b k (k+1) (traceWith e sig b (k+1)) :=
    ⟨ent.here.boot,Nat.le_succ _,rfl,ent.here.covered,ent.balance,ent.calibrated.cut,
      fun _ => ent.pid,ent.current.1,fun _ => ent.current.2⟩
  refine path.fold (AtCut H w e sig b k) init ?_
  intro t a c o cur edge tick
  obtain ⟨cov,atC,_⟩ := edge.actual cur.actual cur.covered
  have seen : ∃ j ≤ t, (traceWith e sig b j).cpu.CPL = 3 :=
    ⟨k,cur.order,ent.src.user.cpu.ready.slot.user.cpl⟩
  have moved := tick.carry ⟨cur.held,cur.extra seen⟩
  exact ⟨cur.boot,Nat.le.step cur.order,atC,cov,cur.balance.advance tick.transport.2,
    tick.clock,fun _ => tick.pid (cur.pid seen),moved.1,fun _ => moved.2⟩

def PhysicalRow (H : Invariant) (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry H w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    PhysicalPlan H w e sig b (fun l y => stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l)
      (k+1) (traceWith e sig b (k+1))

end Kernel.Proofs.Direct.NetRun.DenialVisit
