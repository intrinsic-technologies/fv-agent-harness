import Kernel.Proofs.AssemblyRxFilterHistory
import Kernel.Proofs.AssemblyRxLive
import Kernel.Proofs.HighCopyIngressNetRxFilterNext
import Kernel.Proofs.HighCopyIngressNetRxMaskPc
import Kernel.Proofs.HighCopyIngressAfterReload
import Kernel.Proofs.HighCopyIngressAfterUser
import Kernel.Proofs.HighCopyIngressHistory
import Kernel.Proofs.HighCopyIngressRestCases

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b start a c y : PlatformState} {d j h k : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray} {rx : Rx}
  {poll : Invariant}

theorem EarlierPairs.filterCurrent (earlier : EarlierPairs w e rx sig b k)
    (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k a y)
    (coverage : VisitCoverage) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ k)
    (tick : SlotModel.NetRow.RxFilterTick w e sig b j start h pkt live f k a c o)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned a) :
    InFilter w e rx sig b k a y := by
  have initial := earlier.filterStart ctx coverage first lo tick up
  obtain ⟨_,atJ,cov,_⟩ := tick.fromUser ctx.left.initial first lo up
  obtain ⟨_,_,_,jk,_⟩ := tick.interval
  have prior := (tick.prefix.traced atJ cov).2.2
  have reach : ∀ i, j ≤ i → i ≤ k → InFilter w e rx sig b i
      (traceWith e sig b i) (traceWith (withRx e rx) sig b i) := by
    intro i lower
    induction lower with
    | refl =>
      intro _
      rw [atJ]
      exact initial
    | @step i le ih =>
      intro hi
      have lt : i < k := hi
      obtain ⟨_,left,right⟩ := earlier i lt
      exact (ih (Nat.le_of_lt lt)).next ctx.left.initial.2.1 left right
        ((prior i le lt).notMask _)
  have cur := reach k jk (Nat.le_refl _)
  rw [ctx.left.actual,ctx.right.actual] at cur
  exact cur

def KernelCoverageWithFilter : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {d k : Nat},
    Booted pin w e b → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d → d ≤ k →
    (traceWith e sig b k).cpu.CPL ≠ 3 → CoveredPrefix e sig b (k+1) →
    PairedWithFilter w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)

theorem comparisonFromFilter (h : RestCostedCases poll) (coverage : VisitCoverage)
    (kernel : KernelCoverageWithFilter) : ComparisonWithHistory := by
  intro w e rx sig b k x y ctx earlier
  have hb := ctx.left.initial
  rcases ctx.observed (PortCodec.commandJournal.boot hb sig) historySilent with done | path
  · exact done.required
  by_cases inside : InFilter w e rx sig b k x y
  · exact (ctx.inFilterTick inside).required
  have normal := ctx.pair.extra.control.imp_right (fun right => right.resolve_right inside)
  have pre := laterBackingOfCases h ctx normal path
  obtain ⟨d,lo,first⟩ := path.firstUser
  by_cases ring : x.cpu.CPL = 3
  · have user := userChecked h hb first lo ctx.left.covered
    rw [ctx.left.actual] at user
    obtain ⟨i,chk⟩ := user ring
    have both := ctx.userStep chk.source.slot pre chk.attempt chk.kind
    exact ⟨fun _ => both.1,fun t u left _ right _ => both.2 t u left right⟩
  refine ⟨fun user => (ring user).elim,?_⟩
  intro t u left _ right _
  have step := kernel hb first lo
  rw [ctx.left.actual] at step
  rcases step ring (ctx.coveredNext left) with pair | ⟨up,_,_,_,_,_,_,tick⟩
  · exact pair.effects ctx normal pre left right
  exact (earlier.filterCurrent ctx coverage first lo tick up).retire ctx left right

theorem localFromFilter (h : RestCostedCases poll) (coverage : VisitCoverage)
    (kernel : KernelCoverageWithFilter) (run : InductiveRun Assembly.ExecutionInvariant) :
    InputRule → Local Assembly.ExecutionInvariant Assembly.IngressCondition :=
  ComparisonWithHistory.localRule (comparisonFromFilter h coverage kernel) run

end Kernel.Proofs.Direct.RunIngress
