import Harness.Proofs.ProcessAppSendRegularStep
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.ProcessTransportActiveSetup

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Startup (pcAt)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall Step serviceQuiet)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t : Nat} {s u : Slot.CPU}

private theorem firstStepWithRetry (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s)
    (edge : ServiceStep s u) (src : s.RIP.toNat < 0x100004c6e)
    (write : ProtectedWrite s u) (target : ProtectedTarget u)
    (last : ∀ {j}, i ≤ j → ServiceTrace.During (ServiceTrace.Retry r s) i j →
      Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ j, i ≤ j ∧ j+1 = m ∧ Boundary r j s ∧ Boundary r m u ∧
        ServiceTrace.During (ServiceTrace.Retry r s) i j := by
  rcases ServiceTrace.advanceThrough run.horizon run.view run.forms edge ki it here with
      ⟨retry,cut⟩ | ⟨j,ij,_,retry,jt,before,after⟩
  · refine .inl ⟨fun l il lt => Step.retry (retry l il lt),?_⟩
    intro call
    exact serviceQuiet (cut (serviceUser_iff.mp call.1)) edge src call
  refine .inr ⟨j+1,by omega,jt,?_,j,ij,rfl,before,after,retry⟩
  intro l il lj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lj) with eq | earlier
  · subst l
    exact Step.protectedOf before after target (.inl write.keep)
      run.horizon jt src write.store (last ij retry before after) edge
  · exact Step.retry (retry l il earlier)

theorem lowStepPrefix (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s)
    (edge : ServiceStep s u) (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90)
    (write : ProtectedWrite s u) (target : ProtectedTarget u)
    (last : ∀ {j}, i ≤ j → CleanLow r i j →
      Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ j, i ≤ j ∧ j+1 = m ∧ Boundary r j s ∧ Boundary r m u ∧ CleanLow r i m := by
  have clean {j : Nat} (retry : ServiceTrace.During (ServiceTrace.Retry r s) i j) :
      CleanLow r i j := by
    intro l il lj user
    have same := (retry l il lj (serviceUser_iff.mp user)).1
    rw [same.projection.rip]
    exact ⟨src,clear⟩
  apply (firstStepWithRetry run ki it here edge src write target
    (fun ij retry pre post => last ij (clean retry) pre post)).bind
  rintro m _ mt _ ⟨j,ij,rfl,before,after,retry⟩
  refine .inr ⟨j+1,Nat.le_refl _,mt,.empty,j,ij,rfl,before,after,?_⟩
  intro l il lj user
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lj) with eq | earlier
  · subst l
    rw [before.projection.rip]
    exact ⟨src,clear⟩
  · exact clean retry l il earlier user

theorem lowStepAt (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s)
    (edge : ServiceStep s u) (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90)
    (write : ProtectedWrite s u) (target : ProtectedTarget u)
    (last : ∀ {j}, i ≤ j → Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ j, i ≤ j ∧ j+1 = m ∧ Boundary r j s ∧ Boundary r m u ∧ CleanLow r i m :=
  lowStepPrefix run ki it here edge src clear write target (fun ij _ pre post => last ij pre post)

theorem lowStep (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s)
    (edge : ServiceStep s u) (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90)
    (write : ProtectedWrite s u) (target : ProtectedTarget u)
    (last : ∀ {j}, Boundary r j s → Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ j, i ≤ j ∧ j+1 = m ∧ Boundary r j s ∧ Boundary r m u ∧ CleanLow r i m :=
  lowStepAt run ki it here edge src clear write target (fun _ pre post => last pre post)

theorem stepLow (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s)
    (edge : ServiceStep s u) (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90)
    (write : ProtectedWrite s u) (dest : OrdinaryTarget u.RIP) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      i < m ∧ Boundary r m u ∧ CleanLow r i m := by
  apply (lowStep run ki it here edge src clear write (OrdinaryTarget.protect dest)
    (fun _ b => TlsEntrySp.Observation.low b dest.2.2.2)).bind
  rintro m _ mt _ ⟨j,ij,eq,_,after,low⟩
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,by omega,after,low⟩

theorem lowPath (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (here : Boundary r i s)
    (src : s.RIP.toNat < 0x100004c6e) (clear : s.RIP ≠ pcAt 0x90) (path : Unchanged s u) :
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      Boundary r m u ∧ CleanLow r i m := by
  induction path generalizing i with
  | nil => exact .inr ⟨i,Nat.le_refl _,it,.empty,here,CleanLow.empty⟩
  | cons edge mem dest _ ih =>
    apply (stepLow run ki it here edge src clear (.still mem) dest).bind
    rintro m le mt _ ⟨_,next,first⟩
    apply (ih (Nat.le_trans ki le) mt next dest.2.2.2 dest.1.2).bind
    rintro n _ nt _ ⟨last,tail⟩
    exact .inr ⟨n,Nat.le_refl _,nt,.empty,last,CleanLow.join first tail⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
