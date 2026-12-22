import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ProcessTransportAppEntryBeforeSetup
import Harness.Proofs.ProcessTransportAppEntryStart
import Harness.Proofs.ProcessTransportAppEntryTraceClock
import Harness.Proofs.ProcessTransportInitThroughSpec
import Harness.Proofs.ProcessAppSendRegularSpec
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessOfferStackEntry
import Harness.Proofs.Guarantees.TlsJournalTraceSpec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (serviceArrival mbedCode)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff arrival_iff)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (setupOpOfProof)
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough)
open _root_.Harness.Proofs.Headline.Transport (Socket Reach)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t i n j l : Nat} {s u : Slot.CPU}

namespace Config

theorem localTrace (run : ServiceTrace.Run r k t) (walk : AppSend.RegularPath)
    (one : AppSend.RegularStep) (path : LocalPath s u) (h : TraceVisit r k t i n s)
    (low : s.RIP.toNat < 0x100004c6e) :
    TraceCut r k t i ∨ ∃ m, n ≤ m ∧ TraceVisit r k t i m u ∧ u.RIP.toNat < 0x100004c6e := by
  induction path generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,low⟩
  | read path dest =>
    rcases walk run h.lo h.hi h.atTick low path with
      ⟨steps,last⟩ | ⟨m,le,hi,steps,here⟩
    · exact .inl ⟨h.extend steps,last⟩
    exact .inr ⟨m,le,h.next le hi steps here,dest⟩
  | versions edge write _ dest =>
    rcases one run h.lo h.hi h.atTick edge low write (protectedAt dest)
      (fun {_} _ b => TlsEntrySp.Observation.offset b dest) with
      ⟨steps,last⟩ | ⟨m,le,hi,steps,_,_,_,_,here⟩
    · exact .inl ⟨h.extend steps,last⟩
    exact .inr ⟨m,le,h.next le hi steps here,by rw [dest]; decide⟩
  | join _ _ left right =>
    rcases left h low with done | ⟨q,le,mid,small⟩
    · exact .inl done
    rcases right mid small with done | ⟨m,hi,last,dest⟩
    · exact .inl done
    exact .inr ⟨m,Nat.le_trans le hi,last,dest⟩

variable {op : Secure.SetupOp}

theorem callObservation (p : Secure.Setup.State s i)
    (push : Pushed s u op.fn.pc (pcAt j)) (allow : direct op = true)
    (site : TlsEntrySp.Direct i j) (sp : stackPtr s = 0x103fef930)
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (prior : ArenaBefore r k l)
    (position : BeforeCall r k l [op]) (history : PostHistory r k l)
    (clear : s.RIP ≠ pcAt 0x90)
    (before : Boundary r l s) (after : Boundary r (l+1) u) :
    TlsEntrySp.Observation r l := by
  have bank : QueueProof.ApplicationBank (setupOpOfProof op).fn u := by
    cases op <;> simp [direct] at allow <;> exact True.intro
  have target : u.RIP = pcAt (setupOpOfProof op).fn.pc := by
    rw [(directFacts allow).1]
    exact push.rip
  intro k' stop fn reached
  refine TlsEntrySp.Observation.afterArenaWithSetup
    (TlsEntrySp.Call.start before after p.rip push sp site)
    (bank.arrival after target) first prior ?_ (fun _ _ _ => history) ?_ ?_ reached
  · intro f hit eq
    subst f
    have dst : pcAt (setupOpOfProof op).fn.pc =
        pcAt _root_.Harness.Spec.ServiceSlot.SecureForeign.mbedtls_ssl_setup.pc :=
      (after.projection.rip.trans target).symm.trans (arrival_iff.mp hit).2.2
    have actual : op = .setup := by
      cases op <;> first | rfl | exact absurd dst (by decide)
    subst op
    exact position.setup (by rw [before.projection.rip]; exact clear)
  · intro hit
    have dst : pcAt (setupOpOfProof op).fn.pc =
        pcAt _root_.Harness.Spec.ServiceSlot.SecureForeign.mbedtls_ssl_set_hostname.pc :=
      (after.projection.rip.trans target).symm.trans (arrival_iff.mp hit).2.2
    have actual : op = .hostname := by
      cases op <;> first | rfl | exact absurd dst (by decide)
    subst op
    exact position.hostname
  · intro hit
    have dst : pcAt (setupOpOfProof op).fn.pc =
        pcAt _root_.Harness.Spec.ServiceSlot.SecureForeign.mbedtls_ssl_free.pc :=
      (after.projection.rip.trans target).symm.trans (arrival_iff.mp hit).2.2
    cases op <;> exact absurd dst (by decide)

theorem inside (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    (kl : k ≤ l) (p : Secure.Setup.State s i)
    (push : Pushed s u op.fn.pc (pcAt j)) (args : op.input u)
    (allow : direct op = true) (src : i < 0x1519) (lo : 0x13d4 ≤ j) (hi : j ≤ 0x1519)
    (before : Boundary r l s) (after : Boundary r (l+1) u) :
    InLibrary r k l (l+1) (setupOpOfProof op).fn := by
  obtain ⟨addr,_,code,_⟩ := directFacts allow
  have entered : serviceArrival r l (setupOpOfProof op).fn.pc = true := by
    rw [addr]
    exact arrival_iff.mpr ⟨serviceUser_iff.mpr before.user,serviceUser_iff.mpr after.user,
      after.agree.regs.rip.symm.trans push.rip⟩
  have caller : ¬ mbedCode (r.state l).cpu.RIP := by
    rw [← before.agree.regs.rip]
    exact notLibrary p src
  have library : mbedCode (r.state (l+1)).cpu.RIP := by
    rw [← after.agree.regs.rip,push.rip]
    exact code
  obtain ⟨input,outer⟩ := sampled p push allow args lo hi after
  apply InLibrary.enter run.first key kl entered caller input library
  intro eq
  apply outer
  rw [eq]
  decide

theorem lowReturn (ip : u.RIP = pcAt j) (hi : j ≤ 0x1519) :
    u.RIP.toNat < 0x100004c6e := by
  rw [ip]
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 j).toNat < _
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  omega

end Config

theorem stackAfter (sp : stackPtr s = 0x103fef978)
    (dist : (stackPtr u).toNat + 72 = (stackPtr s).toNat) :
    stackPtr u = 0x103fef930 := by
  rw [sp] at dist
  apply BitVec.eq_of_toNat_eq
  change (stackPtr u).toNat + 72 = 0x103fef978 at dist
  change (stackPtr u).toNat = 0x103fef930
  omega

namespace Config

theorem setterObservation (p : Secure.Setup.State s 0x13cf)
    (push : Pushed s u Secure.SetupOp.arena.fn.pc (pcAt 0x13d4))
    (sp : stackPtr s = 0x103fef930)
    (before : Boundary r l s) (after : Boundary r (l+1) u) :
    TlsEntrySp.Observation r l := by
  have bank : QueueProof.ApplicationBank .mbedtls_memory_buffer_alloc_init u := True.intro
  have target : u.RIP = pcAt 0x10f7b := push.rip
  intro k' stop fn reached
  refine TlsEntrySp.Observation.exempt
    (TlsEntrySp.Call.start before after p.rip push sp (by decide))
    (bank.arrival after target) ?_ reached
  intro f hit
  have eq : pcAt 0x10f7b = pcAt f.pc :=
    (after.projection.rip.trans target).symm.trans (arrival_iff.mp hit).2.2
  cases f <;> first | decide | exact (absurd eq (by decide))

theorem Origin.ofStage {m : Nat} (km : k ≤ m)
    (stage : Init.TraceStage s u 0x13f8) (here : Boundary r m u) : Origin r k m := by
  exact ⟨m,km,Nat.le_refl _,serviceUser_iff.mpr here.user,
    here.projection.rip.trans stage.state.rip,ConfigPath.nil⟩

theorem traceArena (run : ServiceTrace.Run r k t) (key : Main.bootKey r k ≠ none)
    {cfg : FilterConfig} {z : Socket} (reach : Reach cfg z)
    (walk : AppSend.RegularPath) (one : AppSend.RegularStep)
    (offline : TlsTraceOffline) (initPath : Init.SequenceThrough)
    (link : TraceVisit r k t i n s) (p : Secure.Setup.State s 0x13c3)
    (sp : stackPtr s = 0x103fef930) :
    TraceCut r k t i ∨ ∃ m u, TraceVisit r k t i m u ∧
      Secure.Setup.State u 0x13f8 ∧ Secure.Setup.Saved s u ∧ SameTransport s u ∧
      ArenaBefore r k m ∧ Origin r k m := by
  obtain ⟨a,b,pre,point,call,step,args⟩ := prepareArena p
  rcases localTrace run walk one pre.trace link (by rw [p.rip]; decide) with
    done | ⟨q,_,ready,low⟩
  · exact .inl done
  have pos := pre.saved.sp.trans sp
  rcases one run ready.lo ready.hi ready.atTick step low (privatePush point.toPoint call)
      (protectedAt call.rip (by decide)) (setterObservation point call pos) with
    ⟨steps,last⟩ | ⟨j,le,hi,steps,l,ql,eq,before,after⟩
  · exact .inl ⟨ready.extend steps,last⟩
  subst j
  have mid := ready.next le hi steps after
  have kl := Nat.le_trans ready.lo ql
  have entered := inside (op := .arena) run key kl point call args rfl
    (by decide) (by decide) (by decide) before after
  have outer := (sampled (op := .arena) point call rfl args (by decide) (by decide) after).2
  rcases offline run hi after reach entered outer (directFacts (op := .arena) rfl).2.2.2
      (point.toPoint.push call).1.mapped with
    ⟨more,last⟩ | ⟨bTick,later,bound,more,v,lt,here,same,back,_,returned,_⟩
  · exact .inl ⟨mid.extend more,last⟩
  obtain ⟨ret,_,delta,transport⟩ := restore (op := .arena) point call rfl same back
  have current := mid.next later bound more here
  rcases initPath run key current.lo current.hi here ret (delta.sp.trans pos) with
    ⟨tail,last⟩ | ⟨m,bm,mt,tail,u,dest,stage⟩
  · exact .inl ⟨current.extend tail,last⟩
  have fromSetter := here.projection.rip.trans ret.rip
  have strict : bTick < m := by
    rcases Nat.eq_or_lt_of_le bm with eq | earlier
    · subst m
      exact False.elim ((by decide : pcAt 0x13d4 ≠ pcAt 0x13f8)
        (fromSetter.symm.trans (dest.projection.rip.trans stage.state.rip)))
    exact earlier
  exact .inr ⟨m,u,current.next bm mt tail dest,stage.state,
    (pre.saved.join delta).join stage.toSaved,(pre.same.trans transport).trans stage.same,
    ⟨l,bTick,kl,Nat.lt_trans (Nat.lt_succ_self l) lt,strict,entered.entry,
      before.projection.rip.trans point.rip,sampledInput (op := .arena) after rfl args,
      serviceUser_iff.mpr here.user,fromSetter,returned⟩,
    Origin.ofStage (Nat.le_trans current.lo bm) stage dest⟩

end Config
end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
