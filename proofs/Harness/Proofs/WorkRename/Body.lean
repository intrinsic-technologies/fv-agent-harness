import Harness.Proofs.WorkRename.Prefix
import Harness.Proofs.ProcessResultsEditGuardSpec
import Harness.Proofs.ProcessToolsGuardSession

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRename
open ProcessTools (GuardedBody SafeRequest)
open Harness.Proofs.ProcessWorkspace (Paths)
open Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView (nr Call)

variable {r : KernelRun} {k n : Nat}

theorem guardedBody (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (paths : Paths r k n)
    (format : ProcessResults.Edit.GuardedRename) : GuardedBody r k n .rename := by
  intro i f a live j s session tool start entry
  have body : GuardedRename r k n := guardedRename
  obtain ⟨t,q,h,_,guard,_,request⟩ := body.enter entry tool
  obtain ⟨b,jb,trap⟩ := session.route start guard
  have safe : ∀ l, b ≤ l → l < k+n → live [] l t → Call large r.state 1 l →
      SafeRequest r l a := by
    intro l _ _ now _
    have number : nr r.state l = 15 := by
      exact congrArg BitVec.toNat ((session.active now).toSample.rax.trans h.trap.nr)
    constructor <;> rw [number] <;> simp
  obtain ⟨event,v,be,issued,back,resumed⟩ := session.resume trap request safe
  have args := body.arguments h entry paths (session.accepted issued) back.before back.call
    (Nat.lt_of_lt_of_le back.next.order back.hi)
  obtain ⟨u,_,path,reply,second⟩ := body.returned h entry files args back
  obtain ⟨w,formatted,out⟩ := format entry tool h.second reply second
  obtain ⟨l,le,last⟩ := session.route resumed (path.join formatted)
  exact ⟨[event],l,w,_,Nat.le_trans (Nat.le_trans jb be)
    (Nat.le_trans (Nat.le_of_lt back.next.order) le),last,out⟩

end JobChannel.HTTPS.Agent.WorkRename
