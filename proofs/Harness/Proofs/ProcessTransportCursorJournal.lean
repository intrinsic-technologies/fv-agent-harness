import Harness.Proofs.ProcessTransportCursorSession
import Harness.Proofs.ProcessServiceCallsPost
import Harness.Proofs.Guarantees.AuthorizeQuiet

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter
open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

abbrev JournalTarget (pc : BitVec 64) : Prop :=
  pc ≠ pcAt 0x1a82 ∧ pc ≠ pcAt 0x1e309 ∧ pc ≠ pcAt 0x1764 ∧ pc ≠ pcAt 0x17d9

structure JournalLinked (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (s : Slot.CPU) : Prop extends Boundary r (k+n) s where
  reach : Reach cfg z
  bound : k+n ≤ t
  quiet : JournalQuiet r start (k+n)
  calls : PostCalls r start (k+n)

structure JournalSession (start : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (peer : Peer) (s : Slot.CPU) : Prop where
  link : JournalLinked start r k n t cfg z s
  online : z.phase = .online
  network : Recv.NetworkAt s cfg z peer

variable {start k n t : Nat} {r : KernelRun} {s u : Slot.CPU} {cfg : FilterConfig} {z : Socket}

theorem JournalLinked.model {y : Socket} (h : JournalLinked start r k n t cfg z s)
    (reach : Reach cfg y) : JournalLinked start r k n t cfg y s :=
  ⟨h.toBoundary,reach,h.bound,h.quiet,h.calls⟩

variable [zone : SiteScope]

theorem CertStep.source (edge : CertStep s u) : JournalTarget s.RIP := by
  obtain ⟨op,ip,_,_,_,lo,site,_⟩ := edge.checked
  have region := edge.region
  rw [ip] at region ⊢
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    apply site.notPost
    unfold pcAt at eq
    have same := congrArg (fun x : BitVec 64 => (x - JobChannel.Startup.entry).toNat) eq
    simp only [BitVec.add_comm JobChannel.Startup.entry,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at same
    omega
  · intro eq
    unfold pcAt at eq
    have same := congrArg (fun x : BitVec 64 => (x - JobChannel.Startup.entry).toNat) eq
    simp only [BitVec.add_comm JobChannel.Startup.entry,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at same
    omega
  · intro eq
    rw [eq] at region
    exact (by decide : ¬ CallbackSite (pcAt 0x1764)) region
  · intro eq
    rw [eq] at region
    exact (by decide : ¬ CallbackSite (pcAt 0x17d9)) region

theorem CertWalk.source (walk : CertWalk s u) (last : JournalTarget u.RIP) :
    JournalTarget s.RIP := by
  cases walk with
  | nil => exact last
  | cons edge _ => exact edge.source

end JobChannel.HTTPS.Agent.ServiceElf.Transport
