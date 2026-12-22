import Harness.Proofs.ProcessToolsMainEpilogues
import Harness.Proofs.ProcessToolsMainSelected
import Harness.Proofs.ProcessWorkVisitsDispatchInvoke
import Harness.Proofs.ProcessWorkspaceGuard

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution User)
open Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared (CPU)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Startup)
open Harness.Proofs.ProcessWorkRun (ChildCalls)

variable {r : KernelRun} {k n j u : Nat} {s : CPU} {fs : List Frame}
    {f : Frame} {P : RunCondition} {who : Attribution}

theorem Complete.beforeInvoke (done : Complete r k j fs s f) :
    ProcessResults.BeforeInvoke s f :=
  ⟨done.site.ready,done.site.rip,done.buffer,done.sp,done.bp,done.cap,done.flag,done.tag,
    done.len,done.size,done.data⟩

theorem Complete.invoke (done : Complete r k j fs s f)
    (prologue : ProcessResults.Prologue) (header : ProcessResults.GuardedHeader)
    (kernel : Kernel) (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (direct : ∀ tool, tool ≠ .run → GuardedBody r k n tool) (run : RunBody P r k n)
    (hi : u ≤ k+n) (target : User r.state u 1)
    (setup : ChildCalls r k n → Startup r k n) (prior : PriorEntries r k n fs.length)
    (le : j ≤ u) (active : Active r j 1 s) (channels : Channels r k j) :
    Target P r k n u ∨ (PriorEntries r k n (fs.length+1) ∧ Replied r k n fs.length u f) := by
  rcases invokeAt prologue kernel cov pv motion done.beforeInvoke done.argv done.ret active
      done.past le hi target with
    ⟨visit,past,miss⟩ | ⟨l,t,lower,upper,quiet,past,here,action⟩
  · exact .inl (Target.quiet owns setup prior past.current target visit
      (miss u le (Nat.le_refl _)))
  have before : Channels r k l := by
    intro h lo lt call
    rcases Nat.lt_or_ge h j with prev | later
    · exact channels h lo prev call
    exact (quiet h later lt call).elim
  have top := Nat.le_trans upper hi
  rcases action with ⟨a,entry,accepted,saved⟩ | ⟨none,origin,result,out,saved⟩
  · have start : AtEntry r k n fs.length f a l t :=
      ⟨here,past,accepted,entry,saved.epilogues done.toRegisters header kernel first cov pv motion⟩
    have reached := Harness.Proofs.ProcessWorkspace.Guard.simulate kernel cov pv motion direct run
      upper hi target here past accepted entry saved.argv
    rcases start.selected saved.argv owns setup prior before upper hi reached with
      cut | ⟨m,b,result,after,bound,live,kept,current,out⟩
    · exact .inl cut
    refine .inr ⟨prior.next past.current top ?_,?_⟩
    · intro other parsed
      have eq : a = other := Option.some.inj (entry.prepared.symm.trans parsed)
      subst other
      exact ⟨l,t,top,start⟩
    exact saved.reply done.toRegisters header out live kept
      (Nat.le_trans past.lo after) bound current kernel first cov pv motion owns hi target
  refine .inr ⟨prior.next past.current top ?_,?_⟩
  · intro other parsed
    rw [none] at parsed
    contradiction
  exact saved.reply done.toRegisters header out here before past.lo upper past.current
    kernel first cov pv motion owns hi target

end JobChannel.HTTPS.Agent.ProcessTools.Main
