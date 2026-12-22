import Harness.Proofs.ProcessWorkRunChildExec
import Harness.Proofs.ProcessWorkRunChildPair
import Harness.Proofs.ProcessWorkRunChildReturn
import Harness.Proofs.ProcessWorkRunStream
import Harness.Proofs.ProcessWorkRunRows

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.Harness
open Harness.Spec.Runtime Harness.Spec.Headline ToolsShared
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open ProcessView (Call User link)
open ProcessWorkspace (CompilerPath AllocationVacancy ScratchCalls)
open ProcessResults.Run (PartialPump PartialWait)
open Harness.Proofs.ProcessDisclosure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n : Nat}

theorem childrenOfDiagnostic {forms : ProcessTools.Forms}
    (resolve : ProcessPath.Plan) (validate : ProcessFiles.Exec.Validate)
    (commit : ProcessFiles.Exec.Commit) (safe : ProcessFilePool.SafeReply)
    (choice : ProcessSwitch.ChoiceVisits)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (user : FirstUser r.state k) (files : ProcessView.Files.History large r.state k (k+n))
    (retained : Capture.PendingRetention r k n) (drain : PartialPump r k n)
    (wait : PartialWait r k n) (order : ChildStatus.WaitOrder)
    (proof : ProcessTools.RunProof Observed r k n) (origins : Capture.ToolOrigins r k n)
    (scratch : ScratchCalls r k n) (vacancy : AllocationVacancy r k n)
    (paths : CompilerPath r k n)
    (diagnostic : ∀ {q row : Fin 16} {b h l : Nat} {s : CPU},
      Child.Trace r q k n b h → q ≠ 0 → Child.Visit r q b h l s →
      s.RIP = pcAt 0x2143 → Loaded s.external → ProcessResults.StackRoom s →
      0x103ef0408 ≤ (stackPtr s).toNat →
      gpr s 5 = stackPtr s + 0xc0 → (gpr s 0).toInt < 0 →
      (∀ u, b ≤ u → u ≤ h → Transport.live link (r.state u) q) →
      ChildCreate.Binding (r.state l) q 1 row true → Child.NonFile r q h) :
    Children r k n := by
  have follow : ∀ q, ProcessTools.Follows r k n q :=
    fun _ => ProcessTools.follows_pinned kernel cov pv sim sites
  obtain ⟨who,hist,_⟩ := pv.pipes
  have classify : ∀ h q, k ≤ h → h < k+n → Call large r.state q h →
      ToolIO.ToolsImage r k h q → 3 ≤ q.val →
      ToolIO.NoNetwork (r.state h) q ∧
        (ToolIO.FileNumber (r.state h) q →
          ∃ idx f a i, ForkAt r k idx f a i ∧ ExecAt r k i h q a) := by
    intro h q low high issued image big
    have child : User r.state h q := ⟨issued.1,issued.2.1⟩
    have cut := cov.mono (Nat.le_of_lt high)
    obtain ⟨i,birth,origin⟩ := origins h q low (Nat.le_of_lt high) big child image
    obtain ⟨idx,f,a,b,parent,first,w,stage⟩ :=
      Child.stageAt choice kernel cov pv (follow q) proof origin big high issued
    have le : b ≤ h := Nat.le_of_not_lt fun bad => first.2.2.2 h origin.2.1 bad issued
    obtain ⟨row,reader,writer,empty⟩ :=
      Child.inheritedPair choice cov user scratch vacancy proof origin high le first
    have alive : ∀ u, b ≤ u → u ≤ h → Transport.live link (r.state u) q :=
      fun u left right => (origin.2.2.2.2.2.2.2.2 u
        (Nat.le_trans (Nat.le_of_lt first.1) left) right).1
    have slots : Child.ChildSlots r q row b h := ⟨cut,child,alive,writer,empty⟩
    apply stage.classify slots reader
    · exact fun ordinary => ⟨ordinary.1,fun file => (ordinary.2 file).elim⟩
    intro j s wired v issue ip num path vec room stackLow bp bind
    rcases Nat.eq_or_lt_of_le v.hi with eq | lt
    · subst j
      have same := childStream kernel cov pv (follow 1)
        ⟨who,ProcessTools.command_issues kernel cov hist⟩ user files retained drain wait
        order proof origin big child (Nat.le_of_lt high)
      exact ⟨Child.nonPoll _ (by rw [v.active.rax,num]; decide),fun _ =>
        ⟨idx,f,a,i,parent,wired.execAt first origin v.active.toSample image big high same paths
          parent.accepted.2.2.1.first.2 issue num path vec⟩⟩
    obtain ⟨l,t,_,later,pc,mem,sp,base,neg,out⟩ :=
      v.refused w resolve validate commit safe files image big issue num ip lt alive bind
    have nonzero : q ≠ 0 := by
      intro eq
      rw [eq] at big
      exact (by decide : ¬ 3 ≤ (0 : Fin 16).val) big
    have body := diagnostic w nonzero later pc (by rw [mem]; exact vec.image)
      (by unfold ProcessResults.StackRoom; rw [sp]; exact room)
      (by rw [sp]; exact stackLow) (by rw [base,sp,bp]) neg alive out
    exact ⟨body.1,fun file => (body.2 file).elim⟩
  refine ⟨fun h q low high call image big => (classify h q low high call image big).1,?_⟩
  intro h q member other
  obtain ⟨low,high,issue,image,file⟩ := ProcessToolFiles.mem_fileCalls.mp member
  obtain ⟨idx,f,a,i,parent,child⟩ :=
    (classify h q low high issue image (image.resolve_left other).1).2 file
  exact ⟨idx,f,a,i,parent,child,fun _ _ _ later =>
    ExecAt.only (cov.mono (Nat.le_of_lt high)) parent child later⟩

end Harness.Proofs.ProcessWorkRun
