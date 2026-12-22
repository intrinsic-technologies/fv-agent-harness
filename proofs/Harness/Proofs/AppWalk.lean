import Harness.Proofs.Headline.ProcessWireJoinRoute
import Harness.Proofs.ServiceMainResponse
import Harness.Proofs.ServiceDecodeMemory
import Harness.Proofs.ServiceSecureCleanup

noncomputable section

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk

open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Controller (Edition)
open JobChannel.CoreTransfer JobChannel.Network.Fixture
open Slot.ProcessLaunch (ServiceGuest)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def config (r : KernelRun) (k : Nat) : FilterConfig :=
  { Harness.Spec.Deployment.destination.filter with nicMac := Page.card (Slot.pageOf r k) }

structure Resting (r : KernelRun) (k : Nat) (z : Socket) (s : Slot.CPU) : Prop where
  socket : SocketAt s z
  idle : z.phase = .idle
  cleared : Secure.Scrubbed s.external
  address : (Main.bootKey r k).isSome = true →
    Resident s.external Secure.accessAddr (mac (config r k).nicMac)

inductive Control (r : KernelRun) (k : Nat) : Nat → Socket → Slot.CPU → Prop
  | boot {s : Slot.CPU} (guest : ServiceGuest r k s) (access : GlobalAccess s)
      (socket : SocketAt s {}) : Control r k 0 {} s
  | header {n : Nat} {z : Socket} {s root : Slot.CPU} {loop : Main.Loop} (rest : Resting r k z s)
      (supply : Code.Supplies root) (loaded : Decode.Loaded root.external)
      (head : Code.Header root s (Main.bootKey r k) loop)
      (empty : Code.Prefix .requestHead s []) : Control r k n z s
  | post {n : Nat} {z : Socket} {s root caller : Slot.CPU} {loop : Main.Loop} {wire : Bytes} (rest : Resting r k z s)
      (supply : Code.Supplies root) (loaded : Decode.Loaded root.external)
      (call : Code.Posting root caller s (Main.bootKey r k) loop wire) : Control r k n z s
  | reply {n : Nat} {z : Socket} {s root : Slot.CPU} {loop : Main.Loop} {raw : Bytes} (rest : Resting r k z s)
      (supply : Code.Supplies root) (loaded : Decode.Loaded root.external)
      (result : Code.Response root s (Main.bootKey r k) loop raw) (valid : raw ≠ []) :
      Control r k n z s

def Route : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k t : Nat},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    Segments r k t (config r k) (Control r k)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
