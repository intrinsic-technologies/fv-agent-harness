import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessScrubHelperSpec
import Harness.Proofs.ProcessScrubIssue
import Harness.Proofs.LibFieldsDest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Headline (serviceUser)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff TlsHelperPC)
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut Regular AtCall Step)
open JobChannel.Gate
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j k l t : Nat} {a : Slot.CPU} {Q : Nat → Nat → Prop}

theorem transmitHeap (num : gpr a 0 = 34) (j : Nat) (_ij : i ≤ j) (_jt : j < t)
    (here : Boundary r j a) : LibFields.HeapIssue r j := by
  apply LibFields.HeapIssue.outside here
  have number : Kernel.Spec.Machine.gpr a 0 = 34 := num
  refine ⟨?_,?_,?_⟩
  · intro read
    exact ((show (34 : BitVec 64) ≠ 0 by decide) (number.symm.trans read)).elim
  · intro clock
    exact ((show (34 : BitVec 64) ≠ 32 by decide) (number.symm.trans clock)).elim
  · rintro (random | recv)
    · exact ((show (34 : BitVec 64) ≠ 33 by decide) (number.symm.trans random)).elim
    · exact ((show (34 : BitVec 64) ≠ 35 by decide) (number.symm.trans recv)).elim

private def AtEntry (r : KernelRun) (k t : Nat) (a : Slot.CPU) (j : Nat) : Prop :=
  Regular r k t j ∧ PostCalls r j (j+1) ∧ Issue r j ∧ (User r.state j 0 → Boundary r j a)

private theorem asHelper (pc : TlsHelperPC a.RIP) (low : a.RIP.toNat < 0x100004c6e)
    (step : AtEntry r k t a j) : HelperStep r k t j := by
  refine ⟨step.1,step.2.1,step.2.2.1,?_⟩
  intro user
  have here := step.2.2.2 (serviceUser_iff.mp user)
  rw [← here.agree.regs.rip]
  exact ⟨pc.1,low⟩

private theorem retryStep (h : Retry r a j) : AtEntry r k t a j := by
  refine ⟨Step.retry h,?_,fun call => ((h ⟨call.1,call.2.1⟩).2.1 call).elim,
    fun user => (h user).1⟩
  intro m lo hi call
  have eq : m = j := by omega
  subst m
  exact ((h ⟨call.1,call.2.1⟩).2.1 call).elim

private theorem enteredStep (here : Boundary r j a) (entry : Entered r j t a)
    (dst : Destinations a) (num : (gpr a 0).toNat ∈ [32,33,34,35])
    (heap : LibFields.HeapIssue r j) : AtEntry r k t a j := by
  have eq : gpr a 0 = (r.state j).cpu.GPR[0] := here.agree.regs.gpr ⟨0,by decide⟩
  have ok : nr r.state j ∈ [32,33,34,35] := by rw [nr,← eq]; exact num
  have issued : Issue r j := fun _ =>
    ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ok)),a,here,dst⟩
  have ne : nr r.state j ≠ 25 := by
    intro exit
    rw [exit] at ok
    exact (show (25 : Nat) ∉ [32,33,34,35] by decide) ok
  refine ⟨Step.ofIssue issued entry.call ne heap,?_,issued,fun _ => here⟩
  intro m lo hi _
  have same : m = j := by omega
  subst m
  exact ok

private theorem quiet (last : User r.state t 0 → Boundary r t a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) : ¬ AtCall r t := by
  intro call
  have here := last (serviceUser_iff.mp call.1)
  have eq := here.projection.regs 0 (by decide)
  rcases call.2.2 with (zero | one) | exit
  · rw [show gpr a 0 = 0 from eq.symm.trans zero] at num
    revert num
    decide
  · rw [show gpr a 0 = 1 from eq.symm.trans one] at num
    revert num
    decide
  · rw [show gpr a 0 = 25 from eq.symm.trans exit] at num
    revert num
    decide

private theorem throughEntry (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35])
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → During (Retry r a) i j → LibFields.HeapIssue r j) :
    Through (AtEntry r k t a) (fun m => User r.state m 0 → Boundary r m a) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l := by
  rcases h with ⟨steps,cut⟩ | ⟨j,ij,_,steps,jt,here,entry,result⟩
  · exact .inl ⟨fun m lo hi => retryStep (steps m lo hi),cut⟩
  have cover {l : Nat} (gap : Away r.state 0 j l) : During (AtEntry r k t a) i l := by
    intro m im ml
    rcases Nat.lt_trichotomy m j with early | rfl | late
    · exact retryStep (steps m im early)
    · exact enteredStep here entry dst num (heap _ ij jt here steps)
    · exact retryStep (a := a) (fun user => (gap m late ml user).elim)
  rcases result with gap | ⟨l,lt,ret,extra⟩
  · exact .inl ⟨fun m lo hi => cover gap m lo (by omega),
      fun user => (gap t jt (Nat.lt_succ_self _) user).elim⟩
  · have jl := ret.next.order
    exact .inr ⟨l,by omega,lt,cover ret.next.away,j,ij,jl,here,entry,ret,extra⟩

private theorem helperSourcesWithRetries (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → During (Retry r a) i j → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l ∧
        ∀ m, i ≤ m → m < l → serviceUser r m = true → (slotCpu r m).RIP = a.RIP := by
  rcases throughEntry (k := k) h dst num heap with
    ⟨steps,last⟩ | ⟨l,lo,hi,steps,j,ij,jl,here,entry,back,done⟩
  · have below (user : serviceUser r t = true) : (r.state t).cpu.RIP.toNat < 0x100004c6e := by
      rw [← (last (serviceUser_iff.mp user)).agree.regs.rip]
      exact low
    refine .inl ⟨fun m x y => asHelper pc low (steps m x y),quiet last num,?_,below⟩
    intro user
    have here := last (serviceUser_iff.mp user)
    rw [← here.agree.regs.rip]
    exact pc
  · refine .inr ⟨l,lo,hi,fun m x y => asHelper pc low (steps m x y),
      j,ij,jl,here,entry,back,done,?_⟩
    intro m im ml user
    exact ((steps m im ml).2.2.2 (serviceUser_iff.mp user)).projection.rip

theorem Observed.helperSources (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l ∧
        ∀ m, i ≤ m → m < l → serviceUser r m = true → (slotCpu r m).RIP = a.RIP :=
  helperSourcesWithRetries (k := k) h dst num pc (fun j ij jt here _ => heap j ij jt here) low

theorem Observed.helperWithRetries (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → During (Retry r a) i j → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l := by
  rcases helperSourcesWithRetries (k := k) h dst num pc heap low with
    cut | ⟨l,lo,hi,steps,j,ij,jl,here,entry,back,done,_⟩
  · exact .inl cut
  · exact .inr ⟨l,lo,hi,steps,j,ij,jl,here,entry,back,done⟩

theorem Observed.helper (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l :=
  h.helperWithRetries (k := k) dst num pc (fun j ij jt here _ => heap j ij jt here) low

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
