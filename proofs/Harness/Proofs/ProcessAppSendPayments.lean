import Harness.Proofs.ProcessAppSendJournal
import Harness.Proofs.ProcessAppSendSample
import Harness.Proofs.ProcessTransportCursorJournalCalls
import Harness.Proofs.Guarantees.AuthorizeJournal
import Harness.Proofs.Guarantees.AuthorizeSetup

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSecurity (setupOrder confirmation slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ServiceObservable (Offered PaidWrites JournalQuiet TlsResumed
  journalWrite journalReturn setupExtend writeBuffer)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

structure Progress (r : KernelRun) (k n start : Nat) (earlier : List TlsExchange)
    (x : TlsExchange) (input rest : Bytes) : Prop where
  setup : tlsSetupBefore r (k+n+1) start (setupOrder ++ confirmation)
  paid : ∃ ws : List TlsWrite,
    tlsAttempts r k n = earlier ++ [{x with writes := ws.reverse ++ x.writes}] ∧
    PaidWrites r start input ws rest

def Stopped (r : KernelRun) (k n t start : Nat) (earlier : List TlsExchange)
    (x : TlsExchange) (input : Bytes) : Prop :=
  Recorded r k (t-k) start earlier x input false ∧ PostCalls r (k+n) t

variable {r : KernelRun} {k i n m t start : Nat} {earlier : List TlsExchange}
    {x : TlsExchange} {input rest : Bytes} {ok : Bool} {s u a b : Slot.CPU}

theorem Progress.initial (setup : tlsSetupBefore r (k+n+1) start (setupOrder ++ confirmation))
    (previous : tlsAttempts r k n = earlier ++ [x]) :
    Progress r k n start earlier x input input :=
  ⟨setup,[],previous,.nil⟩

theorem Progress.move (h : Progress r k n start earlier x input rest)
    (le : n ≤ m) (quiet : JournalQuiet r (k+n) (k+m)) :
    Progress r k m start earlier x input rest := by
  obtain ⟨ws,history,paid⟩ := h.paid
  exact ⟨setupExtend h.setup (by omega),ws,(quiet.same le).trans history,paid⟩

theorem Progress.close (h : Progress r k n start earlier x input rest)
    (complete : ok = true → rest = []) : Recorded r k n start earlier x input ok := by
  obtain ⟨ws,history,paid⟩ := h.paid
  exact ⟨ws,history,.between paid,fun yes => complete yes ▸ paid⟩

theorem Recorded.move (h : Recorded r k n start earlier x input ok)
    (le : n ≤ m) (quiet : JournalQuiet r (k+n) (k+m)) :
    Recorded r k m start earlier x input ok := by
  obtain ⟨ws,history,cut,paid⟩ := h
  exact ⟨ws,(quiet.same le).trans history,cut,paid⟩

theorem Recorded.stop (h : Recorded r k n start earlier x input ok)
    (bound : k+n ≤ t) (cut : JournalCut r (k+n) t) :
    Stopped r k n t start earlier x input := by
  have quiet : JournalQuiet r (k+n) (k+(t-k)) := by
    rw [Nat.add_sub_of_le (by omega : k ≤ t)]
    exact cut.1
  obtain ⟨ws,history,seen,_⟩ := h.move (m := t-k) (by omega) quiet
  exact ⟨⟨ws,history,seen,fun bad => by contradiction⟩,cut.2⟩

theorem Progress.stop (h : Progress r k n start earlier x input rest)
    (bound : k+n ≤ t) (cut : JournalCut r (k+n) t) :
    Stopped r k n t start earlier x input :=
  (h.close (ok := false) (fun bad => by contradiction)).stop bound cut

theorem Stopped.prepend (h : Stopped r k n t start earlier x input)
    (calls : PostCalls r (k+i) (k+n)) : Stopped r k i t start earlier x input :=
  ⟨h.1,calls.append h.2⟩

structure Pending (r : KernelRun) (k i start : Nat) (earlier : List TlsExchange)
    (x : TlsExchange) (input rest : Bytes) : Prop where
  offer : Offered r start rest (writeBuffer r (k+i+1))
  history : ∃ ws : List TlsWrite,
    tlsAttempts r k (i+1) = earlier ++
      [{x with writes := writeBuffer r (k+i+1) :: (ws.reverse ++ x.writes)}] ∧
    PaidWrites r start input ws rest

theorem Progress.enter (h : Progress r k i start earlier x input rest)
    (hit : serviceArrival r (k+i) SecureForeign.mbedtls_ssl_write.pc = true)
    (entry : Boundary r (k+i+1) s) (attempt : Secure.Attempt rest a b s) :
    Pending r k i start earlier x input rest := by
  obtain ⟨ws,history,paid⟩ := h.paid
  obtain ⟨args,verified⟩ := sampledArgs entry attempt
  exact ⟨⟨args,verified,h.setup⟩,ws,journalWrite history hit,paid⟩

theorem Pending.record (h : Pending r k i start earlier x input rest) :
    Recorded r k (i+1) start earlier x input false := by
  obtain ⟨ws,hist,paid⟩ := h.history
  refine ⟨ws ++ [writeBuffer r (k+i+1)],?_,.last paid h.offer,fun bad => by contradiction⟩
  simpa only [List.reverse_append,List.reverse_singleton,List.append_assoc,
    List.cons_append,List.nil_append] using hist

theorem Pending.returned (h : Pending r k i start earlier x input rest)
    (lt : i+1 < m) (resumed : TlsResumed r (k+i) (k+m-1))
    (top : Kernel.Spec.Machine.stackTop (slotCpu r (k+i+1)) = pcAt ServiceSite.writeResume)
    (out : Boundary r (k+m) u) :
    Recorded r k m start earlier x input false ∧
    (Secure.writeOK (dword u 0) rest →
      Progress r k m start earlier x input (rest.drop (dword u 0).toNat)) := by
  obtain ⟨l,rfl⟩ : ∃ l, m = l+1 := ⟨m-1,by omega⟩
  rw [show k+(l+1)-1 = k+l by omega] at resumed
  obtain ⟨ws,hist,paid⟩ := h.history
  have quiet : JournalQuiet r (k+(i+1)) (k+l) := resumed.quiet
  have previous := (quiet.same (by omega)).trans hist
  have entry := resumed.arrival _ top
  have observed := journalReturn (w := writeBuffer r (k+i+1))
    (ws := ws.reverse ++ x.writes) previous rfl entry
  have count : Kernel.Spec.Machine.dword (r.state (k+l+1)).cpu 0 = dword u 0 :=
    congrArg (fun v : Word => v.setWidth 32) (out.projection.regs 0 (by decide))
  rw [count] at observed
  let w : TlsWrite := {writeBuffer r (k+i+1) with result := some (dword u 0).toInt}
  have offered : Offered r start rest w :=
    ⟨h.offer.args,h.offer.verified,h.offer.setup⟩
  have history : tlsAttempts r k (l+1) =
      earlier ++ [{x with writes := (ws ++ [w]).reverse ++ x.writes}] := by
    rw [List.reverse_append,List.reverse_singleton,List.append_assoc]
    exact observed
  refine ⟨⟨ws ++ [w],history,.last paid offered,fun bad => by contradiction⟩,?_⟩
  intro good
  have small := good.2
  unfold Secure.part at small
  have length : (dword u 0).toInt.toNat = (dword u 0).toNat := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega),Int.toNat_natCast]
  have bound : (dword u 0).toInt.toNat ≤ (rest.take 16384).length := by
    rw [length,List.length_take]
    omega
  have more := paid.step offered (count := (dword u 0).toInt) rfl good.1 bound
  rw [length] at more
  have setup : tlsSetupBefore r (k+i+1) start (setupOrder ++ confirmation) := h.offer.setup
  exact ⟨setupExtend setup (by omega),ws ++ [w],history,more⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
