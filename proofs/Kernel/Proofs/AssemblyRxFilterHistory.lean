import Kernel.Proofs.AssemblyRxPairHistory
import Kernel.Proofs.AssemblyQueueVisits
import Kernel.Proofs.HighCopyIngressNetRxCompareStart
import Kernel.Proofs.HighCopyIngressNetRxOtherRing
import Kernel.Proofs.HighCopyIngressNetRxInterval

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.IngressFilter (callPCs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b start a c : PlatformState} {j h k : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

theorem RxFilterPrefix.ticks {ps : List Addr}
    (path : RxFilterPrefix w e sig b j start h pkt live f ps k a)
    (entry : RunIngress.FilterEntry w e sig b j start) :
    (∃ pre, callPCs f.size = pre ++ ps) ∧
    Span e sig (RxFilterTick w e sig b j start h pkt live f) j start k a := by
  induction path with
  | initial _ _ _ => exact ⟨⟨[],rfl⟩,.zero _ _⟩
  | @issue i x y obs pc tail prev cur _ iss chk ih =>
    obtain ⟨suffix,span⟩ := ih
    refine ⟨?_,span.snoc chk.kernel.edge (.issue ⟨entry,suffix,cur,prev⟩ iss chk)⟩
    obtain ⟨pre,eq⟩ := suffix
    exact ⟨pre ++ [pc],by rw [List.append_assoc]; exact eq⟩
  | pause prev cur p enter leave ih =>
    obtain ⟨suffix,span⟩ := ih
    exact ⟨suffix,(span.snoc enter.kernel.edge
      (.enter ⟨entry,suffix,cur,prev⟩ p enter)).snoc leave.kernel.edge
      (.leave ⟨entry,suffix,cur,prev⟩ p leave)⟩

theorem RxFilterTick.prefix (tick : RxFilterTick w e sig b j start h pkt live f k a c o) :
    Span e sig (RxFilterTick w e sig b j start h pkt live f) j start k a := by
  cases tick with
  | issue cur _ _ | enter cur _ _ => exact (cur.prior.ticks cur.entry).2
  | leave cur p _ =>
    have path := (cur.prior.ticks cur.entry).2
    have hit := cur.run
    have chk := (hit.resume p).1
    exact path.snoc chk.kernel.edge (.enter cur p chk)

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalCases QueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b start a c y : PlatformState} {d j h k : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray} {rx : Rx}

def VisitCoverage : Prop :=
  ∀ {w e sig b j}, Booted pin w e b → CoveredPrefix e sig b j →
    (∃ d ≤ j, (traceWith e sig b d).cpu.CPL = 3) →
    VisitInvariant w e sig b j (traceWith e sig b j)

theorem EarlierPairs.filterStart
    (earlier : EarlierPairs w e rx sig b k)
    (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k a y)
    (coverage : VisitCoverage) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ k)
    (tick : SlotModel.NetRow.RxFilterTick w e sig b j start h pkt live f k a c o)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned a) :
    InFilter w e rx sig b j start (traceWith (withRx e rx) sig b j) := by
  obtain ⟨dj,atJ,_,online⟩ := tick.fromUser ctx.left.initial first lo up
  obtain ⟨reading,_,_,jk,_⟩ := tick.interval
  have initial := earlier.atOrBefore ctx jk
  rw [atJ] at initial
  have ring := (earlier.atOrBefore ctx lo).pair.ring
  have prior := coverage initial.right.initial initial.right.covered
    ⟨d,dj,ring.symm.trans first.1⟩
  have normal : CpuEq start (traceWith (withRx e rx) sig b j) ∨
      InFilter w e rx sig b j start (traceWith (withRx e rx) sig b j) := by
    rcases initial.pair.extra.control with same | ⟨same,_⟩ | inCall
    · exact .inl same.cpu
    · exact .inl same
    · exact .inr inCall
  rcases normal with same | active
  · obtain ⟨_,_,other⟩ := initial.otherRunning prior online
    exact .checking (initial.compareEntry same tick.entry other reading)
  exact active

end Kernel.Proofs.Direct.RunIngress
