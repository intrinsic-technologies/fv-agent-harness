import Kernel.Proofs.RestartTrap

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

namespace Restart
variable {s : TraceStates} {l d t : Nat}

def Hit (s : TraceStates) (t : Nat) : Prop :=
  ∃ a p wr xs, FirstUser s a ∧ Commit s a t p wr xs

theorem Quiet.shorten (quiet : Quiet s l t) (hi : d ≤ t) : Quiet s l d :=
  fun r lo lt => quiet r lo (Nat.lt_of_lt_of_le lt hi)

theorem earlierHit (h : ¬ Quiet s l t) : ∃ r, l ≤ r ∧ r < t ∧ Hit s r := by
  apply Classical.byContradiction
  intro none
  exact h fun r lo lt a p wr xs first commit => none ⟨r,lo,lt,a,p,wr,xs,first,commit⟩

theorem firstHit (le : l ≤ t) (hit : Hit s t) :
    ∃ d, l ≤ d ∧ d ≤ t ∧ Quiet s l d ∧ Hit s d := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases q : Quiet s l t
    · exact ⟨t,le,Nat.le_refl _,q,hit⟩
    obtain ⟨r,lo,lt,h⟩ := earlierHit q
    obtain ⟨d,ld,dr,before,start⟩ := ih r lt lo h
    exact ⟨d,ld,Nat.le_trans dr (Nat.le_of_lt lt),before,start⟩
end Restart

variable [Kernel.Proofs.NetworkConfig]

theorem restartWithFramesOf (release : Restart.ReleaseCounts) (reads : Restart.RejectionReads) :
    RestartWithFrames := by
  intro w e sig b u ret l x i k t p wr xs facts pick run inside first cov commit
  obtain ⟨r,lo,hi,quiet,a,q,write,data,start,hit⟩ :=
    Restart.firstHit (s := Execution.traceWith e sig b) inside.1 ⟨k,p,wr,xs,first,commit⟩
  have earlier : Inside e sig b l r :=
    ⟨lo,fun j lower upper => inside.2 j lower (Nat.le_trans upper hi)⟩
  obtain ⟨checked,changed⟩ := Restart.checkedChange facts.boot start (cov.mono (by omega)) hit
  obtain ⟨d,y,ld,dr,scan,entry,kept⟩ :=
    Restart.selection release reads (Restart.cut earlier checked hit.1 changed) facts pick run
  exact ⟨d,y,ld,Nat.le_trans dr hi,scan,entry,kept,quiet.shorten dr⟩

end Kernel.Proofs.Direct.ProcessPipeVisit
