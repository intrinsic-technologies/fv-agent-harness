import Harness.Proofs.ProcessToolsMainFileNext

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Call Next)
open ToolsShared ToolsArgs ToolsEffects Installer Harness.Spec.Runtime Harness.Spec.Headline
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Receipt)
open Harness.Proofs.ProcessToolFiles (arguments_number)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l i : Nat} {v : BitVec 32} {e : Entry}
    {z s u b : CPU} {op : FileOp} {who : Attribution}

structure FileFlow (r : KernelRun) (k j : Nat) (z s : CPU) (i : Nat) (e : Entry)
    (v : BitVec 32) (op : FileOp) : Prop where
  row : SavedCall z i e v
  active : Active r j 1 s
  prior : Channels r k j
  empty : Pipes.taken r k (j-k) .command = []
  plan : ∃ u, Path OffGate s u ∧ FileTrap r k j z u e op

theorem FileFlow.start (row : SavedCall z i e v) (active : Active r j 1 s)
    (prior : Channels r k j) (empty : Pipes.taken r k (j-k) .command = [])
    (path : Path OffGate s z) : FileFlow r k j z s i e v .opening := by
  have pending : PendingOpen s z i e v := ⟨path,row.caller,row.call⟩
  obtain ⟨_,u,p,trap⟩ := pending.openTrap
  exact ⟨row,active,prior,empty,u,p,.opening trap⟩

theorem FileFlow.visit (h : FileFlow r k j z s i e v op) : CommandVisit r k j := by
  refine .inl ⟨s,h.active,?_⟩
  obtain ⟨u,path,trap⟩ := h.plan
  cases path with
  | nil => exact (trap.site h.row.call.mem).1
  | cons off _ _ => exact off

private theorem kept {code : Word} (trap : FileTrap r k j z u e op)
    (row : SavedCall z i e v) (facts : InstallFacts r k n)
    (pv : ToolsView r k n)
    (lo : k ≤ j) (bound : l ≤ k+n) (next : Next r.state 1 j l)
    (active : Active r j 1 u) (issued : Issued r 1 j u)
    (reply : FileReply r j (k+n) code) (valid : op.valid e code) :
    ∃ b t, Active r l 1 b ∧ Path OffGate b t ∧
      FileDestination r k l z t e (op.after e code) := by
  have opNum := (trap.numbers active).1
  have stable : ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls :=
    (show ∀ x ∈ ([1,4,5,10] : List Nat), x ∈ ProcessTools.ordinaryCalls by decide) _ opNum
  have noOut : ∀ x, ¬ ProcessView.output (r.state j) 1 x := by
    intro x
    unfold ProcessView.output
    unfold ProcessView.nr at opNum
    simp only [List.mem_cons,List.not_mem_nil,or_false] at opNum
    rcases opNum with one | four | five | ten
    · rw [one]; exact id
    · rw [four]; exact id
    · rw [five]; exact id
    · rw [ten]; exact id
  obtain ⟨b,now,post,result⟩ := issued.keptReturn active.toSample facts.kernel facts.cov
    pv lo bound next stable noOut
  have args := (trap.arguments row facts lo (Nat.lt_of_lt_of_le next.order bound)
    active issued.call 0).1
  have value := result.trans (reply.resumed facts.files lo bound issued.call
    (arguments_number args) next)
  subst code
  obtain ⟨t,path,dest⟩ := trap.back row facts lo bound active issued.call next post result valid
  exact ⟨b,t,now,path,dest⟩

theorem FileFlow.step (h : FileFlow r k j z s i e v op) (facts : InstallFacts r k n)
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (lo : k ≤ j) (hi : j < k+n) :
    (¬ Call large r.state 1 j ∧
      ∀ l ≤ k+n, Next r.state 1 j l → ∃ t, FileFlow r k l z t i e v op) ∨
    (Call large r.state 1 j ∧ ToolIO.FileNumber (r.state j) 1 ∧
      ProcessTools.ParentCall r k j ∧ ProcessView.nr r.state j ∈ [1,4,5,10] ∧
      (ProcessView.nr r.state j = 5 → 2 ≤ (r.state j).cpu.GPR[7].toNat) ∧
      op.inRange e ∧ ∃ code, op.valid e code ∧ Receipt r k (k+n) (j,1) (.setup i (op.attempt e code)) ∧
        ∀ l ≤ k+n, Next r.state 1 j l → Channels r k l ∧ Pipes.taken r k (l-k) .command = [] ∧
          ∃ b t, Active r l 1 b ∧ Path OffGate b t ∧ FileDestination r k l z t e (op.after e code)) := by
  obtain ⟨u,path,trap⟩ := h.plan
  cases path with
  | cons off step tail =>
    have miss := (motion j lo hi _ _ h.active step).1
    refine .inl ⟨miss,?_⟩
    intro l bound next
    obtain ⟨same,t,active,p⟩ := Path.advance motion owns lo bound next h.active step off tail
    exact ⟨t,h.row,active,h.prior.quiet next miss,same.trans h.empty,u,p,
      trap.quiet facts.kernel (facts.cov.mono bound) next miss⟩
  | nil =>
    obtain ⟨_,loaded,_,site,ip⟩ := trap.site h.row.call.mem
    rcases h.active.issue facts.kernel facts.cov pv lo hi loaded site ip with ⟨miss,stay⟩ | hit
    · refine .inl ⟨miss,?_⟩
      intro l bound next
      have same := taken_same owns next.start next.away (Nat.le_of_lt next.order) bound
        (fun call _ _ => miss call)
      exact ⟨s,h.row,stay l bound next,h.prior.quiet next miss,same.trans h.empty,s,.nil _,
        trap.quiet facts.kernel (facts.cov.mono bound) next miss⟩
    obtain ⟨file,code,reply,valid,receipt⟩ := trap.record h.row facts lo hi h.active h.empty hit.call
    obtain ⟨number,close⟩ := trap.numbers h.active
    have parent := trap.parent h.active
    refine .inr ⟨hit.call,file,parent,number,close,trap.inRange,code,valid,receipt,?_⟩
    intro l bound next
    have same := taken_same owns next.start next.away (Nat.le_of_lt next.order) bound
      (fun _ _ bad => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at number
        omega)
    exact ⟨h.prior.next next (fun _ => ⟨parent,close⟩),same.trans h.empty,
      kept trap h.row facts pv lo bound next h.active hit reply valid⟩

theorem FileFlow.continueAt {out : Sum Bool FileOp} {t : CPU}
    (row : SavedCall z i e v) (prior : Channels r k l)
    (empty : Pipes.taken r k (l-k) .command = []) (active : Active r l 1 b)
    (path : Path OffGate b t) (dest : FileDestination r k l z t e out) :
    (∃ op, out = .inr op ∧ FileFlow r k l z b i e v op) ∨
      ∃ ok, out = .inl ok ∧
        ((i+1 < 4 ∧ ∃ y e', FileFlow r k l y b (i+1) e' (accumulated v ok) .opening) ∨
         (i+1 = 4 ∧ InputFlow r k l [] b ∧
          (accumulated v ok = 0 → ∃ x, Path OffGate b x ∧ ExitTrap x))) := by
  cases out with
  | inr op => exact .inl ⟨op,rfl,row,active,prior,empty,t,path,dest⟩
  | inl ok =>
    refine .inr ⟨ok,rfl,?_⟩
    obtain ⟨y,back,more | done⟩ := row.afterFile dest
    · obtain ⟨lt,e',saved⟩ := more
      exact .inl ⟨lt,y,e',FileFlow.start saved active prior empty (path.join back)⟩
    obtain ⟨eq,ret,saved⟩ := done
    obtain ⟨x,p,stop | start⟩ := beginInput ret saved empty
    · have go := (path.join back).join p
      exact .inr ⟨eq,⟨active,prior,x,go,.inl stop.2⟩,fun _ => ⟨x,go,stop.2⟩⟩
    exact .inr ⟨eq,⟨active,prior,x,(path.join back).join p,.inr (.inl start.2)⟩,
      fun zero => (start.1 zero).elim⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
