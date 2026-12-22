import Harness.Proofs.ProcessToolsMainReceipts

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Away Call Next User)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open ToolsEffects (Entry)
open Installer (accumulated)
open Harness.Proofs.ProcessWorkspace (Startup)
open Harness.Proofs.ProcessWorkRun (ChildCalls)
open ToolsShared (CPU)

variable {r : KernelRun} {k n j u i : Nat} {e : Entry} {v : BitVec 32}
    {op : FileOp} {who : Attribution} {P : RunCondition} {z s t : CPU}

private theorem ended (facts : InstallFacts r k n)
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (hi : u ≤ k+n) (target : User r.state u 1)
    (lo : k ≤ j) (le : j ≤ u) (active : Active r j 1 s)
    (path : Path OffGate s t) (exit : ExitTrap t)
    (empty : Pipes.taken r k (j-k) .command = [])
    (record : Recorded r k n j i v op) : Target P r k n u := by
  obtain ⟨view,quiet,only⟩ := exitPath facts.kernel facts.cov pv motion owns hi target lo le active
    path exit
  have nil := quiet.same.trans empty
  refine ⟨view,?_,?_⟩
  · intro before call
    obtain ⟨parent,number,noFile⟩ := only before call
    exact Observed.main parent (by rw [number]; decide) noFile
  intro before gap
  obtain ⟨xs,qs,rows,receipts,trace⟩ := record.skip quiet.le quiet.miss
  have added := rows.extend (Nat.le_succ u) (by
    intro h lower upper call file
    have eq : h = u := by omega
    subst h
    exact ((only before call).2.2 file).elim)
  have stopped : Recorded r k n (u+1) i v op := ⟨xs,qs,added,receipts,trace⟩
  apply stopped.closed owns before gap target nil
  intro call
  rw [(only before call).2.1]
  decide

theorem FileFlow.walk (facts : InstallFacts r k n)
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (hi : u ≤ k+n) (target : User r.state u 1)
    (invoke : ∀ l b f, l ≤ u → Active r l 1 b → Channels r k l →
      Complete r k l [] b f → (ChildCalls r k n → Startup r k n) → Target P r k n u)
    (lo : k ≤ j) (le : j ≤ u) (flow : FileFlow r k j z s i e v op)
    (record : Recorded r k n j i v op) : Target P r k n u := by
  generalize dist : u-j = fuel
  induction fuel using Nat.strongRecOn generalizing j z s i e v op with
  | ind d ih =>
    have bound := Nat.le_trans le hi
    rcases Nat.lt_or_eq_of_le bound with step | last
    · rcases flow.step facts pv motion owns lo step with
        ⟨miss,stay⟩ | ⟨call,file,parent,num,close,range,code,valid,receipt,back⟩
      · have logged := record.none miss
        rcases Nat.eq_or_lt_of_le le with eq | lt
        · subst u
          exact ⟨flow.visit,fun _ hit => (miss hit).elim,
            fun before gap => logged.closed owns before gap flow.active.user flow.empty
              (fun hit => (miss hit).elim)⟩
        obtain ⟨l,upper,next⟩ := nextTo facts.kernel facts.cov hi flow.active.user lt target
        obtain ⟨b,again⟩ := stay l (Nat.le_trans upper hi) next
        have later := next.order
        exact ih (u-l) (by omega) (j := l) (by omega) upper again
          (logged.away later next.away) rfl
      have logged := record.issue lo flow.empty call file flow.row.call.entry valid range receipt
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst u
        exact ⟨flow.visit,fun _ _ => Observed.setup parent close flow.empty,
          fun before gap => logged.closed owns before gap flow.active.user flow.empty num⟩
      obtain ⟨l,upper,next⟩ := nextTo facts.kernel facts.cov hi flow.active.user lt target
      have later := next.order
      have top := Nat.le_trans upper hi
      have lower : k ≤ l := by omega
      obtain ⟨channels,empty,b,t,active,path,dest⟩ := back l top next
      rcases FileFlow.continueAt flow.row channels empty active path dest with
        ⟨nextOp,move,again⟩ | ⟨ok,done,rest⟩
      · rw [move] at logged
        change Recorded r k n (j+1) i v nextOp at logged
        exact ih (u-l) (by omega) lower upper again (logged.away later next.away) rfl
      rw [done] at logged
      change Recorded r k n (j+1) (i+1) (accumulated v ok) .opening at logged
      have ready := logged.away later next.away
      rcases rest with ⟨_,y,e',again⟩ | ⟨last,input,failed⟩
      · exact ih (u-l) (by omega) lower upper again ready rfl
      by_cases zero : accumulated v ok = 0
      · obtain ⟨x,p,exit⟩ := failed zero
        exact ended facts pv motion owns hi target lower upper active p exit empty ready
      rw [last] at ready
      have count : (ToolIO.frames r k (l-k)).length ≤ ([] : List Frame).length+1 := by
        unfold ToolIO.frames
        rw [empty]
        exact Nat.zero_le _
      rcases input.collect (P := P) facts.kernel facts.first facts.cov pv motion lower upper hi
        target (by simp) (ready.ready top zero) PriorEntries.zero count with
          stop | ⟨m,c,f,_,le',now,prior,complete,setup⟩
      · exact stop
      exact invoke m c f le' now prior complete setup
    have eq : j = u := by omega
    exact Target.atCut (eq ▸ flow.visit) (by omega)

end JobChannel.HTTPS.Agent.ProcessTools.Main
