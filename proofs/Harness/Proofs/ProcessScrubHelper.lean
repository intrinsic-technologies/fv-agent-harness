import Harness.Proofs.ProcessScrubHelperSpec
import Harness.Proofs.ProcessScrubPhysical
import Harness.Proofs.ProcessTransportBioInterior

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView (User Call)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k i j t : Nat} {s u v : Slot.CPU}

private theorem atCallback (b : Boundary r j s) (step : CertStep s u) :
    CallbackSite (r.state j).cpu.RIP ∧ (r.state j).cpu.RIP.toNat < 0x100004c6e := by
  have pc : (r.state j).cpu.RIP = s.RIP := b.rip
  rw [pc]
  exact ⟨step.region,certLow step⟩

theorem HelperStep.noCall (h : Regular r k t j) (miss : ¬ Call large r.state 0 j)
    (region : serviceUser r j = true →
      CallbackSite (r.state j).cpu.RIP ∧ (r.state j).cpu.RIP.toNat < 0x100004c6e) :
    HelperStep r k t j := by
  refine ⟨h,?_,fun call => (miss call).elim,region⟩
  intro l jl lt
  have eq : l = j := by omega
  subst l
  exact fun call => (miss call).elim

theorem HelperStep.retry (h : ServiceTrace.Retry r s j) (step : CertStep s u) :
    HelperStep r k t j := by
  refine HelperStep.noCall (Step.retry h) (fun call => (h ⟨call.1,call.2.1⟩).2.1 call) ?_
  intro user
  exact atCallback (h (ServiceObservable.serviceUser_iff.mp user)).1 step

theorem HelperStep.ordinary (before : Boundary r j s) (after : Boundary r (j+1) u)
    (safe : ProtectedWrite s u) (target : ProtectedTarget u)
    (p : Horizon r k t) (jt : j < t) (step : CertStep s u)
    (tls : TlsEntrySp.Observation r j) : HelperStep r k t j := by
  refine HelperStep.noCall (Step.protectedOf before after target (.inl safe.keep)
    p jt (certLow step) safe.store tls step.service) ?_ (fun _ => atCallback before step)
  intro call
  have user := after.user.1
  rw [call.2.2.1] at user
  contradiction

theorem HelperCut.ofStep (quiet : CertQuiet) (step : CertStep s u)
    (away : s.RIP ≠ pcAt ServiceSite.post) (last : User r.state t 0 → Boundary r t s) :
    HelperCut r t := by
  refine ⟨fun call => quiet (last (ServiceObservable.serviceUser_iff.mp call.1)) step call,?_,
    fun user => (atCallback (last (ServiceObservable.serviceUser_iff.mp user)) step).2⟩
  intro user
  have b := last (ServiceObservable.serviceUser_iff.mp user)
  obtain ⟨op,ip,_,_,_,low,site,_⟩ := step.checked
  have pc : (r.state t).cpu.RIP = s.RIP := b.rip
  rw [pc]
  refine ⟨ip.symm ▸ site.region,away,?_⟩
  intro eq
  have same := congrArg BitVec.toNat (ip.symm.trans eq)
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 op.off).toNat = 0x10001e309 at same
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat] at same
  omega

theorem helperThrough (advance : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) :
    HelperThrough := by
  intro r k i t s u p view forms walk
  induction walk generalizing i with
  | nil =>
    intro _ _ it b _
    exact .inr ⟨i,Nat.le_refl _,it,fun _ lo hi => False.elim (by omega),b⟩
  | @cons s u v step safe target rest ih =>
    intro away ki it b endTls
    rcases advance p view forms step.service ki it b with
      ⟨retry,last⟩ | ⟨j,ij,_,retry,jt,before,after⟩
    · exact .inl ⟨fun l il lt => HelperStep.retry (retry l il lt) step,
        HelperCut.ofStep quiet step away last⟩
    · have append {l : Nat} (tail : ServiceTrace.During (HelperStep r k t) (j+1) l) :
          ServiceTrace.During (HelperStep r k t) i l := by
        intro m im ml
        rcases Nat.lt_trichotomy m j with early | rfl | late
        · exact HelperStep.retry (retry m im early) step
        · exact HelperStep.ordinary before after safe target p jt step
            (TlsEntrySp.Observation.walk after rest.walk (fun dest => endTls dest))
        · exact tail m late ml
      rcases ih (i := j+1) target.2.1 (by omega) jt after endTls with
        ⟨tail,stop⟩ | ⟨l,jl,lt,tail,back⟩
      · exact .inl ⟨append tail,stop⟩
      · exact .inr ⟨l,by omega,lt,append tail,back⟩

end Harness.Proofs.ProcessScrub
