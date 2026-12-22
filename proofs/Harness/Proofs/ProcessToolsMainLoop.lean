import Harness.Proofs.ProcessToolsMainInvoke
import Harness.Proofs.ProcessToolsMainStarting

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User)
open Harness.Spec.Headline Harness.Spec.Runtime
open ToolsShared (CPU)
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Startup)
open Harness.Proofs.ProcessWorkRun (ChildCalls)

variable {r : KernelRun} {k n j u : Nat} {s : CPU} {fs : List Frame}
    {f : Frame} {P : RunCondition}

theorem commands (prologue : ProcessResults.Prologue) (header : ProcessResults.GuardedHeader)
    (kernel : Kernel) (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (direct : ∀ tool, tool ≠ .run → GuardedBody r k n tool)
    (run : RunBody P r k n) (hi : u ≤ k+n) (target : User r.state u 1)
    (le : j ≤ u) (active : Active r j 1 s) (channels : Channels r k j)
    (done : Complete r k j fs s f) (setup : ChildCalls r k n → Startup r k n)
    (prior : PriorEntries r k n fs.length) : Target P r k n u := by
  obtain ⟨who,hist,_⟩ := pv.pipes
  have owns := command_issues kernel cov hist
  generalize left : (ToolIO.frames r k n).length - fs.length = fuel
  induction fuel using Nat.strongRecOn generalizing j s fs f with
  | ind d ih =>
    rcases done.invoke prologue header kernel first cov pv motion owns direct run
        hi target setup prior le active channels with cut | ⟨more,reply⟩
    · exact cut
    rcases reply with ⟨visit,now,only⟩ | ⟨l,b,lo,upper,current,flow⟩
    · refine Target.current owns setup prior now target visit ?_ ?_
      · intro before call
        obtain ⟨parent,op,noFile⟩ := only before call
        exact Observed.main parent (List.mem_cons_of_mem 0 op) noFile
      intro before call _ bad
      have op := (only before call).2.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at op
      omega
    have rank := current.1
    have earlier : PriorEntries r k n (ToolIO.frames r k (l-k)).length := by
      rw [rank]
      exact more
    have ready : SetupAt r k n l := fun _ => setup
    rcases flow.collect (P := P) kernel first cov pv motion lo upper hi target
        (validFrames r k (l-k)) ready earlier (Nat.le_succ _) with
      cut | ⟨m,c,g,_,bound,live,priorCalls,next,_⟩
    · exact cut
    have count := done.past.current.1
    have length := (frames_mono r k (show j-k ≤ n by omega)).length_le
    exact ih ((ToolIO.frames r k n).length - (ToolIO.frames r k (l-k)).length)
      (by omega) bound live priorCalls next earlier rfl

theorem replay (launch : ToolsLaunch) (img : r.world.elfTools = ToolsElf.image)
    (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (handler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (facts : InstallFacts r k n)
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (prologue : ProcessResults.Prologue)
    (header : ProcessResults.GuardedHeader)
    (direct : ∀ tool, tool ≠ .run → GuardedBody r k n tool)
    (run : RunBody P r k n) : Replay P r k n := by
  apply replayOfCommands launch img start handler facts pv motion
  intro u hi target l b f le live channels done setup
  exact commands prologue header facts.kernel facts.first facts.cov pv motion direct run hi target
    le live channels done setup PriorEntries.zero

end JobChannel.HTTPS.Agent.ProcessTools.Main
