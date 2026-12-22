import Kernel.Proofs.HighCopyIngressNetRxOnlineGuard
import Kernel.Proofs.HighCopyIngressNetRxParkRest
import Kernel.Proofs.HighCopyIngressNetRxLive
import Kernel.Proofs.AssemblyQueueAdminLive
import Kernel.Proofs.NicBarNetTxHead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def PairedWithFilter (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k a c o =>
  PairedAll w e sig b k a c o ∨ (¬ Tx.nicOffline KernelLinkMap.pinned a ∧
    ∃ i start h pkt live f, SlotModel.NetRow.RxFilterTick w e sig b i start h pkt live f k a c o)

end Kernel.Proofs.Direct.RunIngress

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open RunGuardCold (ParkLocal)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {o : StepObs} {i : Fin 16} {ip : Addr}
  {H : Invariant} {V : Resume.Post}

structure MatchedTick (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  priv : a.cpu.CPL = 0
  rest : CheckedRest w e sig b k a c o
  paired : RunIngress.PairedWithFilter w e sig b k a c o
  guard : GuardStep w e sig b k
  clock : ClockCut e sig b (k+1) c
  pid : PidRun (traceWith e sig b) k → PidRun (traceWith e sig b) (k+1)
  carry : Carry H w e sig b k a → Carry H w e sig b (k+1) c

def MatchedPlan (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (a : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (MatchedTick H w e sig b) n k a V

theorem PhysicalTick.matched (s : PhysicalTick H w e sig b k a c o) :
    MatchedTick H w e sig b k a c o :=
  ⟨s.priv,s.transport.1.1,.inl s.transport.1.2,s.transport.2,s.clock,s.pid,s.carry⟩

theorem PhysicalPlan.matched (p : PhysicalPlan H w e sig b V k a) :
    MatchedPlan H w e sig b V k a := by
  obtain ⟨d,pos,run⟩ := p
  exact ⟨d,pos,run.map fun _ _ _ _ _ s => s.matched⟩

theorem MatchedTick.receive (s : RxMatchedTick w e sig b j k a c o) :
    MatchedTick VisitInvariant w e sig b k a c o :=
  ⟨s.1.1.priv,s.1.2,s.2,s.1.1.guard,s.1.1.clock,s.1.1.pid,s.1.1.carry⟩

theorem rxLive (ent : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (accepts : (regRax (traceWith e sig b j).cpu).toNat = 35 ∧
      Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (queue : LiveQueueCut e sig b j (traceWith e sig b j)) :
    MatchedPlan VisitInvariant w e sig b (fun l y =>
      AnswerStop w e sig b j i l y ∧ Transfer (traceWith e sig b) j l ∧
      ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨num,svc⟩ := accepts
  have nr : regRax (traceWith e sig b j).cpu = 35 := BitVec.eq_of_toNat_eq (by simpa using num)
  obtain rfl := serviceSlot ent.src svc
  have res : RxResident e sig b j (traceWith e sig b j) := by
    intro up
    obtain ⟨_,h,_,managed⟩ := queue.1 up
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨cost,pos,path⟩ := rxAnswerPlanGuard ent.backedVisit.forgetBacking call svc nr
    (rxCallCutOfEntry ent call res)
  refine ⟨cost,pos,(path.history.map (Q := MatchedTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => MatchedTick.receive s).weaken ?_⟩
  rintro l y ⟨span,_,out,stop⟩
  have rest := span.map (Q := RxRestTick w e sig b j) fun _ _ _ _ _ s => RxMatchedTick.rest s
  exact ⟨stop,out.transfer,out.parkRest ent rest stop,out.issuing ent queue.1,
    out.adminLive ent queue.1 queue.2⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
