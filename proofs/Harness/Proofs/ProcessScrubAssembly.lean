import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessScrubEvidence
import Harness.Proofs.ProcessScrubFootprints
import Harness.Proofs.ProcessScrubGaps
import Harness.Proofs.ProcessScrubObserved
import Harness.Proofs.ServiceObservable

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Kernel.Spec.Machine Kernel.Spec.Guarantees
open JobChannel.Controller (Edition)
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio (Projection)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {s u : SlotCPU} {r : KernelRun} {k a t : Nat} {ed : Edition}

private theorem sample {x : Word} {n : Nat} (agree : Projection s u)
    (zero : Contains u.external x n (fun _ => 0)) :
    Contains s.external x n (fun _ => 0) :=
  fun i lt => (agree.bytes _).trans (zero i lt)

private theorem sampleResident {x : Word} {n : Nat} (agree : Projection s u)
    (zero : Resident u.external x (List.replicate n 0)) :
    Contains s.external x n (fun _ => 0) := by
  apply sample agree
  intro i lt
  rw [zero i (by rw [List.length_replicate]; exact lt), List.getElem_replicate]

private theorem Scratch.sampled (h : Scratch u) (agree : Projection s u) :
    temporaryBuffersClear s :=
  ⟨sampleResident agree h.1, sampleResident agree h.2.1,
    fun i lt => (agree.bytes _).trans (h.2.2 i lt)⟩

theorem PostReturns.wiped (returned : PostReturns) (pin : PinnedRun r ed)
    (first : FirstUser r.state k) (kt : k ≤ t) (cov : r.Covered t)
    (lib : TlsLibraryContractAt r t) (call : AtCall r t) : requestsWiped r k t := by
  intro i ki it post
  obtain ⟨j,ij,jt,back,v,w,entry,leave,localZero,scratch⟩ :=
    returned r ed pin k t first kt cov lib call i ki it post
  have base : localBase (slotCpu r (i+1)) = localBase v := by
    unfold localBase
    rw [entry.sp]
  refine ⟨j,ij,jt,back,?_,scratch.sampled leave⟩
  rw [base]
  exact sampleResident leave localZero

theorem held (startup : Launches) (writes : Footprints) (pin : PinnedRun r ed)
    (first : FirstUser r.state k) (kt : k ≤ t) (cov : r.Covered t) (lib : TlsLibraryContractAt r t)
    (ka : k ≤ a) (atCut : a < t) (arrived : serviceArrival r a ServiceSite.pageConsumed = true) :
    ClearPage (slotCpu r t) ∧ (¬ Wiping r a t → KeyLive (slotCpu r t) (Main.bootKey r k)) := by
  obtain ⟨root,v,w,run,agree⟩ := startup r ed pin k t first kt cov lib a ka atCut arrived
  have guest := run.held
  have live : KeyLive (slotCpu r (a+1)) (Main.bootKey r k) :=
    ServiceObservable.key_move (s := w) ⟨guest.page,guest.rejected,guest.active⟩
      (fun x _ => agree.bytes x)
  have changes := writes r ed pin k t first kt cov lib a ka atCut arrived
  constructor
  · have page : ∀ j, a < j → j ≤ t → Code.ClearPage (slotCpu r j) := by
      intro j aj jt
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases start : a = j
        · subst j
          exact live.page
        apply (ih (by omega) (by omega)).move
        intro x lo hi
        apply Classical.byContradiction
        intro diff
        have outside := (changes j (by omega) jt x (.inr ⟨lo,hi⟩) diff).1.2
        change x.toNat < 0x100de7db0 at outside
        omega
    exact page t atCut (Nat.le_refl _)
  · intro noErase
    apply ServiceObservable.key_interval live atCut
    intro j aj jt x secret
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,ai,ij,site,dst⟩ := (changes j aj jt x secret diff).2
    exact noErase ⟨i,ai,Nat.lt_trans ij jt,site,dst⟩

private theorem failureSite (p : Code.Port) :
    pcAt p.site = pcAt CodePort.failure.site ↔ p = .failure := by
  cases p <;> simp [Code.Port.site, CodePort.site] <;> decide

private theorem liveAtCall (calls : Calls) (startup : Launches) (writes : Footprints)
    (posts : PostReturns) (pin : PinnedRun r ed) (first : FirstUser r.state k)
    (kt : k ≤ t) (cov : r.Covered t) (lib : TlsLibraryContractAt r t) (call : AtCall r t) :
    let s := slotCpu r t
    let cleared := Contains s.external access accessSize (fun _ => 0)
    ClearPage s ∧ requestsWiped r k t ∧ temporaryBuffersClear s ∧
      (gpr s 0 = 25 → cleared) ∧
      (gpr s 0 = 0 ∨ gpr s 0 = 1 → apart (gpr s 6) (gpr s 2).toNat ∧
        (s.RIP = pcAt CodePort.failure.site → cleared) ∧
        (s.RIP ≠ pcAt CodePort.failure.site → KeyLive s (Main.bootKey r k))) := by
  obtain ⟨a,ka,atCut,arrived,v,agree,cold,site⟩ := calls r ed pin k t first kt cov lib call
  obtain ⟨page,live⟩ := held startup writes pin first kt cov lib ka atCut arrived
  refine ⟨page,posts.wiped pin first kt cov lib call,cold.sampled agree,?_⟩
  rcases site with ⟨p,before,ip,args,safe,lt,cleared,kept⟩ | ⟨rc,exit⟩
  · constructor
    · intro exit
      rw [agree.regs 0 (by decide)] at exit
      have nr : p.fd ≠ 25 := by cases p <;> decide
      exact False.elim (nr (args.syscall.symm.trans exit))
    · intro _
      have fail : (slotCpu r t).RIP = pcAt CodePort.failure.site ↔ p = .failure := by
        rw [agree.rip,ip]
        exact failureSite p
      refine ⟨?_,fun ip => sampleResident agree (cleared (fail.mp ip)),
        fun ip => live (kept (mt fail.mpr ip))⟩
      rw [agree.regs 6 (by decide),agree.regs 2 (by decide)]
      exact args.safe safe lt
  · refine ⟨fun _ => sampleResident agree exit.zero,?_⟩
    intro pipe
    have nr : gpr (slotCpu r t) 0 = 25 := (agree.regs 0 (by decide)).trans exit.nr
    rw [nr] at pipe
    exact False.elim ((by decide : ¬ ((25 : Word) = 0 ∨ (25 : Word) = 1)) pipe)

theorem scrubAtCuts (startup : Launches) (writes : Footprints)
    (posts : PostReturns) (calls : Calls) : Headline.ScrubAtCuts := by
  intro r ed pin t cov lib
  obtain ⟨kt,first⟩ := ProcessCut.start r t
  unfold KeyScrubbed
  rw [Nat.add_sub_of_le kt]
  rcases first with first | ⟨eq,kernel⟩
  · constructor
    · intro a ka atCut arrived
      obtain ⟨page,live⟩ := held startup writes pin first kt cov lib ka atCut arrived
      refine ⟨page,fun uncalled => live ?_⟩
      rintro ⟨i,ai,it,site,dst⟩
      exact uncalled i ai it site dst
    · intro user op pipe exitCall nr
      exact liveAtCall calls startup writes posts pin first kt cov lib ⟨user,op,nr⟩
  · constructor
    · intro a lo hi
      exact False.elim ((Nat.not_le_of_lt hi) (eq ▸ lo))
    · intro user
      exact False.elim (kernel t (Nat.le_refl _) (ServiceObservable.serviceUser_iff.mp user).1)

theorem scrubFromTrace (startup : PageOnce → Launches) (frame : SuspendedBytes)
    (trace : Observed) : Headline.ScrubAtCuts :=
  scrubAtCuts (startup trace.pageOnce)
    (footprints trace.userWrites (gapWrites frame trace.issued)) trace.postReturns trace.calls

end Harness.Proofs.ProcessScrub
