import Harness.Proofs.AppWalk
import Harness.Proofs.ProcessTransportColdSpec
import Harness.Proofs.ServiceDecode

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open Kernel.Spec.Guarantees Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Controller (Edition)
open Slot.ProcessLaunch (ServiceGuest)
open AppWalk (Resting config)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Run (r : KernelRun) (k t : Nat) : Prop where
  pin : ∃ ed : Edition, PinnedRun r ed
  horizon : Horizon r k t
  first : FirstUser r.state k
  view : ViewAt r k t
  tls : TlsLibraryContractAt r t
  forms : ExecutesForms r t
  dispatch : Dispatches r k t
  sends : SendReturns r t

def Next (r : KernelRun) (k n t : Nat) (z : Socket) (P : Slot.CPU → Prop) : Prop :=
  WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t (config r k) z u ∧ P u

def Boot : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {s root : Slot.CPU},
    Run r k t → ServiceGuest r k s → ColdMain r k s root →
    Linked r k n t (config r k) {} root →
    Next r k n t {} fun u => Resting r k {} u ∧
      Code.Supplies root ∧ Decode.Loaded root.external ∧
      ∃ began, Code.Header root u (Main.bootKey r k) (Main.start began) ∧
        Code.Prefix .requestHead u []

def Header : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root s : Slot.CPU} {loop : Main.Loop},
    Run r k t → Linked r k n t (config r k) z s → Resting r k z s →
    Code.Supplies root → Decode.Loaded root.external →
    Code.Header root s (Main.bootKey r k) loop → Code.Prefix .requestHead s [] →
    Next r k n t z fun u => Resting r k z u ∧
      ∃ caller q,
        let result := History.check loop.history q
        Code.Posting root caller u (Main.bootKey r k) (loop.booked result.1 result.2) result.2

def Reply : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root s : Slot.CPU}
    {loop : Main.Loop} {raw : Bytes},
    Run r k t → Linked r k n t (config r k) z s → Resting r k z s →
    Code.Supplies root → Decode.Loaded root.external →
    Code.Response root s (Main.bootKey r k) loop raw → raw ≠ [] →
    Next r k n t z fun u => Resting r k z u ∧
      Code.Header root u (Main.bootKey r k)
        {loop with history := (History.reply Decode.fn loop.history raw).1} ∧
      Code.Prefix .requestHead u []

def Rejected : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root s : Slot.CPU},
    Run r k t → Linked r k n t (config r k) z s →
    Code.Rejected root s (Main.bootKey r k) → WireFromTls r t

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
