import Harness.Proofs.ProcessToolsMainSaved
import Harness.Proofs.ProcessToolsMainFlow
import Harness.Proofs.ProcessToolsSetup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution Call Next)
open ToolsShared ToolsArgs ToolsEffects Installer Harness.Spec.Runtime Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace (Receipt)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j i : Nat} {who : Attribution}
    {s w t a u z : CPU} {v : BitVec 32} {e : Entry} {ok : Bool}

structure SavedCall (z : CPU) (i : Nat) (e : Entry) (v : BitVec 32) : Prop where
  caller : SetupFrame z
  call : FileCall z i e v
  saved : ReturnPC z.external

theorem SavedCall.afterFile (h : SavedCall z i e v) (done : FileDone z s ok) :
    ∃ u, Path OffGate s u ∧
      ((i+1 < 4 ∧ ∃ e', SavedCall u (i+1) e' (accumulated v ok)) ∨
        (i+1 = 4 ∧ MainResult u (accumulated v ok) ∧ ReturnPC u.external)) := by
  obtain ⟨limit,_⟩ := List.getElem?_eq_some_iff.mp h.call.entry
  change i < 4 at limit
  obtain ⟨y,path,delta,caller,ready⟩ := done.boundaryChanged h.caller h.call
  have ret := h.saved.setup delta
  by_cases eq : i+1 = 4
  · rw [eq] at ready
    obtain ⟨u,tail,mem,result⟩ := ready.returnMainSame caller
    exact ⟨u,path.join tail,.inr ⟨eq,result,by rw [mem]; exact ret⟩⟩
  have lt : i+1 < 4 := by omega
  obtain ⟨u,row,diff,pending⟩ := ready.nextFileChanged caller (by omega) lt
  exact ⟨u,path.join pending.path,.inl ⟨lt,row,pending.frame,pending.call,ret.setup diff⟩⟩

structure Starting (r : KernelRun) (k j : Nat) (s w t a u : CPU) : Prop where
  before : BeforeMkdir r k j s w t a u
  saved : ReturnPC w.external

theorem Starting.visit (h : Starting r k j s w t a u) : CommandVisit r k j := by
  refine .inl ⟨s,h.before.active,?_⟩
  cases h.before.path with
  | nil =>
    unfold OffGate
    rw [h.before.setup.trap.atTrap.rip]
    decide
  | cons off _ _ => exact off

theorem Starting.step (h : Starting r k j s w t a u)
    (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (handler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (kernel : Kernel) (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (files : ProcessView.Files.History large r.state k (k+n))
    (motion : Follows r k n 1) (owns : CommandIssues r k n who)
    (lo : k ≤ j) (hi : j < k+n) :
    (¬ Call large r.state 1 j ∧
      ∀ l ≤ k+n, Next r.state 1 j l → ∃ b, Starting r k l b w t a u) ∨
    (FirstMkdir r j u ∧ ProcessTools.ParentCall r k j ∧
      Receipt r k (k+n) (j,1) (.setup 0 mkdirAttempt) ∧
      ∀ l ≤ k+n, Next r.state 1 j l → ∃ b z, Active r l 1 b ∧ Channels r k l ∧
        Pipes.taken r k (l-k) .command = [] ∧ Path OffGate b z ∧ SavedCall z 0 compiler 1) := by
  rcases h.before.step kernel cov pv motion owns lo hi with ⟨miss,again⟩ | issued
  · refine .inl ⟨miss,?_⟩
    intro l bound next
    obtain ⟨b,pre⟩ := again l bound next
    exact ⟨b,pre,h.saved⟩
  have op : ProcessView.nr r.state j = 12 := by rw [ProcessView.nr,issued.nr]; rfl
  have parent : ProcessTools.ParentCall r k j :=
    .ordinary (by rw [op]; decide) issued.network
  refine .inr ⟨issued,parent,issued.receipt start handler first cov lo hi h.before.quiet,?_⟩
  intro l bound next
  have prior : Channels r k j := fun m _ lt call => (issued.fresh m lt call).elim
  have history := prior.next next (fun _ => ⟨parent,fun bad => by omega⟩)
  have empty := taken_same owns next.start next.away (Nat.le_of_lt next.order) bound
    (fun _ _ bad => by omega)
  have status := issued.returned files lo bound next (issued.result start handler first cov lo)
  obtain ⟨b,active,resume,ret⟩ := issued.resume kernel cov pv lo bound next
  obtain ⟨z,pending,saved⟩ := h.before.setup.toOpenSaved h.saved resume (by rw [ret]; exact status)
  exact ⟨b,z,active,history,empty.trans h.before.quiet,pending.path,pending.frame,pending.call,saved⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
