import Kernel.Proofs.NicExecIngressLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {rx : Rx} {j k : Nat}

def EarlierPairs (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop :=
  ∀ i < k, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b i
      (traceWith e sig b i) (traceWith (withRx e rx) sig b i) ∧
    Edge e sig i (traceWith e sig b i) (traceWith e sig b (i+1)) (obsWith e sig b i) ∧
    Edge (withRx e rx) sig i (traceWith (withRx e rx) sig b i)
      (traceWith (withRx e rx) sig b (i+1)) (obsWith (withRx e rx) sig b i)

theorem EarlierPairs.atOrBefore (earlier : EarlierPairs w e rx sig b k)
    (now : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y) (le : j ≤ k) :
    Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b j (traceWith e sig b j)
      (traceWith (withRx e rx) sig b j) := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst j
    rwa [now.left.actual,now.right.actual]
  exact (earlier j lt).1

def ComparisonWithHistory : Prop :=
  ∀ {w e rx sig b k x y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y →
    EarlierPairs w e rx sig b k → Required w e rx sig b k x y

theorem ComparisonWithHistory.prefix (rule : ComparisonWithHistory)
    (run : InductiveRun Assembly.ExecutionInvariant) (inputs : InputRule) (hb : Booted pin w e b)
    (handling : Handling w e rx) (hl : CoveredPrefix e sig b k)
    (hr : CoveredPrefix (withRx e rx) sig b k) :
    EarlierPairs w e rx sig b k ∧ Pair Assembly.IngressCondition w e rx sig b k
      (traceWith e sig b k) (traceWith (withRx e rx) sig b k) := by
  induction k with
  | zero =>
    exact ⟨fun i lt => False.elim (Nat.not_lt_zero i lt),.init hb .start⟩
  | succ k ih =>
    have lc := hl.mono (Nat.le_succ k)
    have rc := hr.mono (Nat.le_succ k)
    obtain ⟨past,pair⟩ := ih lc rc
    have ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k (traceWith e sig b k)
        (traceWith (withRx e rx) sig b k) :=
      ⟨handling,reached run hb lc,reached run (boot hb rx) rc,pair,inputs⟩
    obtain ⟨t,left,pl⟩ := (ctx.left.attempt run).resolve_left (hl k (Nat.lt_succ_self k))
    obtain ⟨u,right,pr⟩ := (ctx.right.attempt run).resolve_left (hr k (Nat.lt_succ_self k))
    have el : Edge e sig k (traceWith e sig b k) _ _ := left.retire
    have er : Edge (withRx e rx) sig k (traceWith (withRx e rx) sig b k) _ _ := right.retire
    obtain ⟨_,lx,lo⟩ := el.actual rfl lc
    obtain ⟨_,ry,ro⟩ := er.actual rfl rc
    constructor
    · intro i lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | prev
      · subst i
        rw [lx,lo,ry,ro]
        exact ⟨ctx,el,er⟩
      exact past i prev
    rw [lx,ry]
    exact ((rule ctx past).2 t u left pl right pr).advance ctx left right

theorem ComparisonWithHistory.localRule (rule : ComparisonWithHistory)
    (run : InductiveRun Assembly.ExecutionInvariant) (inputs : InputRule) : Local Assembly.ExecutionInvariant Assembly.IngressCondition := by
  have applyAt : ∀ {w e rx sig b k x y}, Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y →
      Required w e rx sig b k x y :=
    fun ctx => rule ctx (rule.prefix run ctx.inputs ctx.left.initial ctx.handling
      ctx.left.covered ctx.right.covered).1
  refine ⟨fun _ _ _ => .start,?_,?_,inputs⟩
  · intro w e rx sig b k x y ctx
    exact (applyAt ctx).1
  · intro w e rx sig b k x y t u ctx
    exact (applyAt ctx).2 t u

end Kernel.Proofs.Direct.RunIngress
