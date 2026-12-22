import Harness.Proofs.ProcessTransportBioFirst
import Harness.Proofs.ProcessTransportQueueProof

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof

open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open Kernel.Spec.Machine (stackTop dword gpr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i k n m t : Nat} {cfg : FilterConfig}
    {z y : Socket} {peer q : Peer} {s u v : Slot.CPU} {f : SecureForeign}

theorem streamCount (h : Session r k n t cfg z peer s) :
    (tlsTransportOut r k n).length = z.prior.length + 1 := by
  rw [h.link.exactOffers]
  simp [Socket.streams,h.online]

theorem Eligible.input (h : Eligible r k n z s) (lib : TlsLibraryContractAt r t)
    (current : Session r k n t cfg z peer s) (lt : k+n < t)
    (hit : callbackEntry r (k+n) = true) :
    Dead s ∨ z.q.pending ++ callbackData r (k+n) = callbackData r (k+n) ++ z.q.pending := by
  rcases h with d | empty | ⟨a,b,late,lo,idx,bytes,quiet⟩
  · exact .inl d
  · exact .inr (by rw [empty,List.nil_append,List.append_nil])
  obtain ⟨j,g,call,resume,outer⟩ := late.caller
  have rule := (lib k call.first (by omega) call.key).2.1 j g a b call.lo call.before
    late.later (by omega) call.entry call.caller call.args
    (fun inside => outer (Segment.site inside)) resume.pending late.hit late.nonempty
    late.user late.back late.status late.first
  have eq : callbackData r (k+n) = callbackData r (k+a) := by
    apply rule.2.2 n lo lt (idx.trans (streamCount current).symm) hit
    intro x left right
    rw [mbedSendEntry,quiet.quiet (k+x) (by omega) (by omega),Bool.false_and]
  exact .inr (by rw [bytes,eq])

def LastOffer (r : KernelRun) (k i n t : Nat) (f : SecureForeign) : Prop :=
  ∀ j, n ≤ j → k+j < t → InLibrary r k i (k+j) f → callbackEntry r (k+j) = false

def NegativeReturn (r : KernelRun) (k i n t : Nat) : Prop :=
  ∀ l, k+n < l → l ≤ t → serviceUser r l = true →
    mbedReturn (slotCpu r (i+1)) (slotCpu r l) →
    (∀ j, i < j → j < l → serviceUser r j = true →
      ¬ mbedReturn (slotCpu r (i+1)) (slotCpu r j)) →
    (dword (slotCpu r l) 0).toInt < 0

inductive During (r : KernelRun) (k i n t : Nat) (f : SecureForeign)
    (z : Socket) (s : Slot.CPU) : Prop where
  | ready (ok : Eligible r k n z s)
      (clear : f ≠ .mbedtls_ssl_close_notify → Clear z s)
  | waiting (last : LastOffer r k i n t f)
      (ordinary : f ≠ .mbedtls_ssl_close_notify →
        Eligible r k n z s ∧ mbedBioCapable f ∧ NegativeReturn r k i n t)

theorem During.clear (h : Clear z s) : During r k i n t f z s :=
  .ready h.eligible (fun _ => h)

theorem During.keep (h : During r k i n t f z s) (le : n ≤ m)
    (dead : Dead s → Dead v) (same : y.q.pending = z.q.pending)
    (prior : y.prior = z.prior) (silent : Unsent r (k+n) (k+m)) :
    During r k i m t f y v := by
  cases h with
  | ready ok clear =>
    exact .ready (ok.keep le dead same prior silent) (fun ne => (clear ne).keep dead same)
  | waiting last ordinary =>
    refine .waiting (fun j bound => last j (Nat.le_trans le bound)) ?_
    intro ne
    obtain ⟨ok,cap,neg⟩ := ordinary ne
    exact ⟨ok.keep le dead same prior silent,cap,fun l lo => neg l (by omega)⟩

theorem During.returned (h : During r k i n t f z s)
    (live : InLibrary r k i (k+n) f) (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (lt : n < m) (leave : Linked r k m t cfg z v) (same : SameTransport s v)
    (quiet : NoSend r (k+n) (k+m)) (back : mbedReturn (slotCpu r (i+1)) (slotCpu r (k+m))) :
    (f ≠ .mbedtls_ssl_close_notify → Eligible r k m z v) ∧
    (f ≠ .mbedtls_ssl_close_notify → (mbedBioCapable f → 0 ≤ (dword v 0).toInt) → Clear z v) := by
  cases h with
  | ready ok clear =>
    exact ⟨fun _ => ok.preserve (Nat.le_of_lt lt) same (.ofNoSend quiet),
      fun ne _ => (clear ne).preserve same⟩
  | waiting _ ordinary =>
    refine ⟨fun ne => (ordinary ne).1.preserve (Nat.le_of_lt lt) same (.ofNoSend quiet),?_⟩
    intro ne good
    obtain ⟨_,cap,neg⟩ := ordinary ne
    have failed := neg (k+m) (by omega) leave.bound (serviceUser_iff.mpr leave.user) back (by
      intro j lo hi user
      by_cases prior : j ≤ k+n
      · exact live.pending j lo prior user
      intro ret
      have region : CallbackSite (slotCpu r j).RIP := quiet.region j (by omega) hi user
      exact outer (ret.1 ▸ region))
    have value : dword (slotCpu r (k+m)) 0 = dword v 0 :=
      congrArg (fun x => x.setWidth 32) (leave.toBoundary.liftGpr 0)
    rw [value] at failed
    have nonneg := good cap
    exact False.elim (by omega)

private theorem afterSend (lib : TlsLibraryContractAt r t)
    (live : InLibrary r k i (k+n) f) (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (cap : mbedBioCapable f) (hit : callbackEntry r (k+n) = true)
    (clear : f ≠ .mbedtls_ssl_close_notify → Clear z s)
    (later : n+1 < m) (next : Session r k m t cfg y q v) (inside : InLibrary r k i (k+m) f)
    (back : mbedReturn (slotCpu r (k+n+1)) (slotCpu r (k+m)))
    (finish : Bio.Completed (physicalEnv r k t) u v cfg (offer z (callbackData r (k+n)))
      y (callbackData r (k+n)) z.q.pending)
    (dead : Dead s → Dead v)
    (first : ¬ Dead v → ∀ j, k+n+1 ≤ j → j < k+m → serviceUser r j = true →
      ¬ mbedCode (r.state j).cpu.RIP) : During r k i m t f y v := by
  by_cases stopped : Dead v
  · exact During.clear (.inl stopped)
  have user := serviceUser_iff.mpr next.link.user
  have rule := (lib k live.first (by have := next.link.bound; omega) live.key).2
  have out : ¬ mbedInsideRegion (stackTop (slotCpu r (i+1))) :=
    fun h => outer (Segment.site h)
  by_cases close : f = .mbedtls_ssl_close_notify
  · subst f
    refine .waiting ?_ (fun ne => False.elim (ne rfl))
    intro j lo hi pending
    apply rule.2 i n m j live.lo live.before later lo hi live.entry live.caller live.args
      out pending.pending hit user back (first stopped)
    have value : dword (slotCpu r (k+m)) 0 = dword v 0 :=
      congrArg (fun x => x.setWidth 32) (next.link.toBoundary.liftGpr 0)
    rw [value]
    rcases finish.result with ⟨_,neg⟩ | ⟨_,_,_,timeout⟩ | ⟨_,⟨_,err⟩|⟨_,full⟩⟩
    · exact .inl neg
    · have code : gpr v 0 = 0xffff9800 := timeout.status
      exact .inl (by rw [dword,code]; decide)
    · have code : gpr v 0 = 0xffff9400 := err
      exact .inl (by rw [dword,code]; decide)
    · have count : (dword v 0).toInt = ((mbedSendData r (k+n)).length : Int) := full
      have nonneg : 0 ≤ (dword v 0).toInt := by rw [count]; omega
      rw [BitVec.toInt_eq_toNat_of_lt (BitVec.toInt_pos_iff.mp nonneg)] at count
      exact .inr (Int.ofNat_inj.mp count)
  have empty := (clear close).resolve_left (fun d => stopped (dead d))
  rcases finish.result with ⟨d,_⟩ | ⟨_,tail,_,timeout⟩ | ⟨tail,_⟩
  · exact During.clear (.inl d)
  · rw [empty,List.append_nil] at tail
    by_cases zero : callbackData r (k+n) = []
    · exact During.clear (.inr (tail.trans zero))
    have status := (next.link.toBoundary.liftGpr 0).trans timeout.status
    have timeoutAt : LiveTimeout r k n m :=
      ⟨hit,zero,later,user,back,status,first stopped,⟨i,f,live,inside,outer⟩⟩
    have ok : Eligible r k m y v :=
      .inr (.inr ⟨n,m,timeoutAt,Nat.le_refl _,streamCount next,tail,.empty⟩)
    have expiry := rule.1 i f n m live.lo live.before later
    refine .waiting ?_ (fun _ => ⟨ok,cap,?_⟩)
    · intro j lo hi pending
      exact (expiry (by omega) live.entry live.caller live.args out inside.pending hit zero
        user back status (first stopped)).1 (k+j) (by omega) hi pending.pending
    · intro l lo hi
      exact (expiry (by omega) live.entry live.caller live.args out inside.pending hit zero
        user back status (first stopped)).2.1 l lo hi
  · exact During.clear (.inr (tail.trans empty))

theorem sendChecked (current : Session r k n t cfg z peer s)
    (p : Horizon r k t) (view : ViewAt r k t) (lib : TlsLibraryContractAt r t)
    (live : InLibrary r k i (k+n) f) (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (lt : k+n < t) (dest : Boundary r (k+n+1) u) (here : Http.Cpu.At u 0x1630)
    (ok : During r k i n t f z s) (sim : Simulates r k t)
    (push : Bio.Callee r k t cfg 0xceb 0xc9f) (poll : Bio.Callee r k t cfg 0x75d 0xcbb) :
    WireFromTls r t ∨ ∃ m y q v, n+1 < m ∧ Session r k m t cfg y q v ∧
      InLibrary r k i (k+m) f ∧ (Dead s → Dead v) ∧ During r k i m t f y v ∧
      y.prior = z.prior ∧ y.input = z.input ++ callbackData r (k+n) ∧
      Bio.Completed (physicalEnv r k t) u v cfg (offer z (callbackData r (k+n)))
        y (callbackData r (k+n)) z.q.pending := by
  have entry : serviceArrival r (k+n) ServiceSite.sendBlock = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr current.link.user,serviceUser_iff.mpr dest.user,
      dest.rip.trans here.ip⟩
  have hit : callbackEntry r (k+n) = true := by
    rw [callbackEntry,entry,Bool.true_and]
    exact live.here
  rcases ok with ⟨eligible,clear⟩ | ⟨last,_⟩
  · rcases Session.sendFirst current p view lib live outer lt dest here
        (eligible.input lib current lt hit) sim push poll with
      done | ⟨m,y,q,v,later,next,_,inside,back,finish,stopped,first⟩
    · exact .inl done
    have dead : Dead s → Dead v := fun d => (stopped d).1
    have cap := (live.bio lib lt outer (serviceUser_iff.mpr current.link.user)
      (serviceUser_iff.mpr dest.user) (.inl (dest.rip.trans here.ip))).1
    exact .inr ⟨m,y,q,v,later,next,inside,dead,
      afterSend lib live outer cap hit clear later next inside back finish dead first,
      finish.same.prior,finish.same.input,finish⟩
  · exact False.elim (Bool.false_ne_true ((last n (Nat.le_refl _) lt live).symm.trans hit))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
