import Harness.Proofs.ProcessTransportAppFinishJournal
import Harness.Proofs.ProcessTransportAppFinishEdge
import Harness.Proofs.ProcessTransportCursorJournalCalls
import Harness.Proofs.ProcessAppSendQuiet
import Harness.Proofs.ProcessTransportServiceJournal
import Harness.Proofs.Guarantees.AuthorizeJournal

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

open Kernel.Spec.Execution
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {start : Nat}

theorem toJournalRoute (path : AppSend.CleanWalk s u) : JournalRoute s u := by
  induction path with
  | nil => exact .nil _
  | cons step site _ rest => exact .cons step site.target rest

theorem Segment.journal (path : Segment s u) : JournalRoute s u := by
  induction path with
  | nil => exact .nil _
  | step edge dest _ _ _ => exact .one edge dest.2.2
  | join _ _ first second => exact first.join second

open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsResumed)
variable {call back : Nat} {f : SecureForeign}

theorem Prepared.journalEntry (entry : Prepared s u v vs call back f)
    (link : JournalLinked start r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (first : FirstUser r.state k) (key : Main.bootKey r k ≠ none) :
    JournalCut r start t ∨ ∃ i, n ≤ i ∧ JournalLinked start r k (i+1) t cfg z v ∧
      InLibrary r k (k+i) (k+i+1) f ∧
      ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (k+i+1))) := by
  rcases link.serviceWalk p view forms (toJournalRoute entry.path.clean) with
    cut | ⟨j,lj,next,_⟩
  · exact .inl cut
  rcases next.retryProtected p (P := fun b => Boundary r (b+1) v)
      (fun b lo => p.advance view forms entry.edge (by omega)) with
    cut | ⟨i,li,lt,src,dst,_⟩
  · exact .inl cut
  have last := src.advance lt dst (by rw [entry.push.rip]; exact entry.dest.target)
  exact .inr ⟨i,Nat.le_trans lj li,last,entry.enter first key (by omega) src.toBoundary dst⟩

theorem fresh (link : JournalLinked start r k n t cfg z s) :
    JournalLinked (k+n) r k n t cfg z s :=
  ⟨link.toBoundary,link.reach,link.bound,fun _ lo hi => by omega,PostCalls.empty⟩

theorem extendCut (link : JournalLinked start r k n t cfg z s)
    (cut : JournalCut r (k+n) t) : JournalCut r start t :=
  ⟨link.quiet.join cut.1,link.calls.append cut.2⟩

theorem Prepared.journalReturn {i : Nat} {w : Slot.CPU} {y : Socket}
    (entry : Prepared s u v vs call back f)
    (link : JournalLinked start r k (i+1) t cfg z v)
    (last : JournalLinked (k+m) r k m t cfg y w) (later : i+1 < m)
    (result : LibraryReturn f v w) (ne : f ≠ .mbedtls_ssl_read)
    (resumed : TlsResumed r (k+i) (k+m-1)) (calls : PostCalls r (k+i+1) (k+m)) :
    JournalLinked start r k m t cfg y w := by
  have dest : JournalTarget w.RIP := by
    rw [(entry.resume result ne).1.rip]
    exact entry.safeBack.2.2
  have boundary : Boundary r (k+m-1+1) w := by
    rw [show k+m-1+1 = k+m by omega]
    exact last.toBoundary
  have before : JournalCut r (k+i+1) (k+m-1) :=
    ⟨resumed.quiet,calls.restrict (Nat.le_refl _) (by omega)⟩
  have after := before.advance boundary dest
  rw [show k+m-1+1 = k+m by omega] at after
  exact ⟨last.toBoundary,last.reach,last.bound,
    link.quiet.join after.1,link.calls.append after.2⟩

theorem preserveJournal {i : Nat} {peer : Peer}
    (session : JournalSession start r k n t cfg z peer s)
    (view : ViewAt r k t) (last : JournalLinked i r k m t cfg z u)
    (same : SameTransport s u) : JournalSession i r k m t cfg z peer u :=
  ⟨last,session.online,session.network.preserve last.reach same (.backed (last.backed view))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
