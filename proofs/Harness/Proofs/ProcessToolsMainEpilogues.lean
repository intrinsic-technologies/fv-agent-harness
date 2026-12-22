import Harness.Proofs.ProcessToolsMainReply
import Harness.Proofs.ProcessToolsMainCurrent
import Harness.Proofs.ToolsBinary

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Call User)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open ToolsShared (CPU)
open Harness.Proofs.ProcessWorkspace (Epilogues)

variable {r : KernelRun} {k j n i u : Nat} {fs : List Frame} {f : Frame}
    {a : Tools.Action} {s main origin : CPU}

theorem validFrames (r : KernelRun) (k n : Nat) :
    ∀ g ∈ ToolIO.frames r k n, g.ok .command :=
  ToolsBinary.received_ok _ _

private theorem inputOnly (kernel : Kernel) (first : FirstUser r.state k)
    (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (hi : u < k+n) (call : Call large r.state 1 u)
    (ok : ∀ g ∈ fs, g.ok .command) (bound : (ToolIO.frames r k (u-k)).length = fs.length)
    (lo : k ≤ j) (le : j ≤ u) (flow : InputFlow r k j fs s) :
    ¬ ToolIO.FileNumber (r.state u) 1 := by
  generalize dist : u-j = fuel
  induction fuel using Nat.strongRecOn generalizing j s with
  | ind d ih =>
    rcases flow.step kernel first cov pv motion ok lo (Nat.lt_of_le_of_lt le hi) with
        ⟨g,ready⟩ | ⟨here,more⟩
    · have raised := ready.past.current.1
      have length := (frames_mono r k (show j-k ≤ u-k by omega)).length_le
      omega
    rcases Nat.eq_or_lt_of_le le with same | lt
    · subst u
      exact (here call).2.2
    obtain ⟨l,upper,next⟩ := nextTo kernel cov (Nat.le_of_lt hi) flow.active.user lt
      ⟨call.1,call.2.1⟩
    obtain ⟨b,again⟩ := more l (Nat.le_trans upper (Nat.le_of_lt hi)) next
    have later := next.order
    exact ih (u-l) (by omega) (j := l) (by omega) upper again rfl

theorem InvokeSaved.epilogues (saved : InvokeSaved main origin) (regs : Registers main)
    (header : ProcessResults.GuardedHeader) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (channels : Channels r k (k+n)) :
    Epilogues r k n i f a j origin := by
  intro _ es l b result _ upper active past _ out h le hi call file same
  obtain ⟨_,hist,_⟩ := pv.pipes
  have owns := command_issues kernel cov hist
  rcases saved.reply regs header out active (channels.limit upper) past.lo le past.current
      kernel first cov pv motion owns (Nat.le_of_lt hi) ⟨call.1,call.2.1⟩ with
    ⟨_,_,seen⟩ | ⟨m,t,lo,before,current,flow⟩
  · exact (seen hi call).2.2 file
  exact inputOnly kernel first cov pv motion hi call (validFrames r k (m-k))
    (same.trans current.1.symm) lo before flow file

end JobChannel.HTTPS.Agent.ProcessTools.Main
