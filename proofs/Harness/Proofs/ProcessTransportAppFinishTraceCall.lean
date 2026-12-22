import Harness.Proofs.ServiceStringPostHistory
import Harness.Proofs.ProcessTransportAppFinishTraceSteps
import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ProcessTlsEntrySpCall
import Harness.Proofs.ProcessOfferStackEntry

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open QueueProof (ApplicationBank)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff)

variable {root call back : Nat} {f : SecureForeign}

theorem FinishCall.index (site : FinishCall call back f) :
    TlsEntrySp.Direct call back := by
  cases site <;> decide

theorem FinishCall.low (site : FinishCall call back f) :
    (pcAt call).toNat < 0x100004c6e ∧ pcAt call ≠ pcAt 0x90 := by
  cases site <;> decide

theorem FinishCall.protectedPC (site : FinishCall call back f) :
    pcAt f.pc ≠ pcAt 0x49b8 ∧ pcAt f.pc ≠ pcAt 0x1a82 ∧ pcAt f.pc ≠ pcAt 0x18cc := by
  cases site <;> decide

theorem FinishCall.notSetup (site : FinishCall call back f) :
    pcAt f.pc ≠ pcAt SecureForeign.mbedtls_ssl_setup.pc := by
  cases site <;> decide

theorem FinishCall.called (site : FinishCall call back f) (g : SecureForeign) :
    pcAt f.pc = pcAt g.pc → g = f := by
  cases site <;> cases g <;> decide

theorem FinishCall.freePC (site : FinishCall call back f) :
    f = .mbedtls_ssl_free → call = 0x1887 := by
  cases site <;> decide

theorem FinishCall.notSetter (site : FinishCall call back f) :
    f ≠ .mbedtls_ssl_set_hostname := by
  cases site <;> decide

abbrev NeedsPost (f : SecureForeign) := PostAllowed f ∨ f = .mbedtls_ssl_free

theorem Prepared.protectedTarget (entry : Prepared s u v vs call back f) :
    ProtectedTarget v := by
  obtain ⟨a,b,c⟩ := entry.site.protectedPC
  unfold ProtectedTarget
  rw [entry.push.rip]
  exact ⟨a,b,fun eq => (c eq).elim⟩

theorem Prepared.observe (entry : Prepared s u v vs call back f)
    (addr : (stackPtr s).toNat = 0x103fef960) (bank : ApplicationBank f v)
    (run : ServiceTrace.Run r k t) (arena : ArenaBefore r k n)
    (prior : NeedsPost f → PostHistory r k n)
    (src : Boundary r n u) (dst : Boundary r (n+1) v) : TlsEntrySp.Observation r n := by
  have dist : (stackPtr u).toNat + 32 = 0x103fef980 := by rw [entry.sp,addr] <;> decide
  have called (g : SecureForeign) (hit : serviceArrival r n g.pc = true) : g = f :=
    entry.site.called g ((dst.projection.rip.trans entry.push.rip).symm.trans
      (arrival_iff.mp hit).2.2)
  intro k' j op site
  refine TlsEntrySp.Observation.afterArena
    (.frame src dst entry.point entry.push dist (by decide) entry.site.index)
    (bank.arrival dst entry.push.rip) run.first arena
    (TlsEntrySp.Observation.notSetup dst entry.push.rip entry.site.notSetup) ?_ ?_ ?_ site
  · intro g hit need
    have eq := called g hit
    subst g
    exact prior need
  · intro hit
    exact False.elim (entry.site.notSetter (called .mbedtls_ssl_set_hostname hit).symm)
  · intro hit
    have eq := entry.site.freePC (called .mbedtls_ssl_free hit).symm
    exact (src.projection.rip.trans entry.point.rip).trans (congrArg pcAt eq)

theorem alertBank (entry : Prepared s u v vs 0x185e 0x1863 .mbedtls_ssl_close_notify)
    (bank : FinishBank vs) : ApplicationBank .mbedtls_ssl_close_notify v := by
  obtain ⟨w,b,bp,rfl⟩ := bank
  exact .close entry.point entry.push

theorem disposalBank (safe : WithoutBio f) : ApplicationBank f v := by
  cases f <;> try exact True.intro
  all_goals exact (absurd safe (by unfold WithoutBio; decide))

theorem Prepared.traceEntry (entry : Prepared s u v vs call back f)
    (run : ServiceTrace.Run r k t)
    (key : Main.bootKey r k ≠ none) (arena : ArenaBefore r k root)
    (start : Visit r k root t n z s)
    (addr : (stackPtr s).toNat = 0x103fef960) (bank : ApplicationBank f v)
    (prior : NeedsPost f → PostHistory r k n) :
    Stopped r k root t ∨ ∃ j, n ≤ j ∧ CleanLow r n j ∧
      (slotCpu r j).RIP = pcAt call ∧ Visit r k root t (j+1) z v ∧
      InLibrary r k j (j+1) f ∧ ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (j+1))) := by
  rcases entry.path.steps.trace run start with cut | ⟨i,li,mid,before⟩
  · exact .inl cut
  have low : u.RIP.toNat < 0x100004c6e ∧ u.RIP ≠ pcAt 0x90 := by
    rw [entry.point.rip]
    exact entry.site.low
  have step := AppSend.lowStepPrefix run mid.lo mid.hi mid.here entry.edge low.1 low.2
    (Write.push entry.point entry.push).protect entry.protectedTarget
    (fun ij gap src dst =>
      entry.observe addr bank run (arena.mono (Nat.le_trans mid.fromRoot ij))
        (fun need => (prior need).low (Nat.le_trans li ij) (before.join gap)) src dst)
  rcases mid.toPrefix.follow step with cut | ⟨m,_,pre,j,lj,eq,src,dst,retries⟩
  · exact .inl cut
  subst m
  have lowBefore : CleanLow r n j :=
    before.join (fun x a b => retries x a (Nat.lt_succ_of_lt b))
  exact .inr ⟨j,Nat.le_trans li lj,lowBefore,src.projection.rip.trans entry.point.rip,
    ⟨pre,dst,start.reach⟩,
    entry.enter run.first key (Nat.le_trans mid.lo lj) src dst⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
