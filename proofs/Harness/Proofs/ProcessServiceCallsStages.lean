import Harness.Proofs.ProcessServiceCalls
import Harness.Proofs.ProcessServiceCallsTrace
import Harness.Proofs.ProcessScrubPhysicalSpec
import Harness.Proofs.AppWalkPost
import Harness.Proofs.ServiceMainContinue

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees
open X86Proofs
open JobChannel.CoreTransfer JobChannel.Gate
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Step Cut Scratch Wiping Completed AtCall Regular)
open JobChannel.Controller (Edition)
open Slot.ProcessLaunch (ServiceGuest)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Run (r : KernelRun) (k t : Nat) : Prop where
  pin : ∃ ed : Edition, PinnedRun r ed
  horizon : Horizon r k t
  first : FirstUser r.state k
  view : ViewAt r k t
  tls : TlsLibraryContractAt r t
  forms : ExecutesForms r t
  dispatch : Dispatches r k t
  earlier : ∀ j, k ≤ j → j < t → During (Step r k j) k j

structure Visit (r : KernelRun) (k t i : Nat) (s : Slot.CPU) : Prop where
  lo : k ≤ i
  hi : i ≤ t
  here : Boundary r i s
  history : HighSys.History r k i
  scratch : Scratch s

structure Live (r : KernelRun) (k t i : Nat) (s : Slot.CPU) : Prop
    extends Visit r k t i s where
  launch : ∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true ∧
    ¬ Wiping r a i

abbrev Stage (r : KernelRun) (k t i : Nat) (Q : Nat → Prop) : Prop :=
  Through (Step r k t) (Cut r k) i t Q

abbrev Terminal (r : KernelRun) (k t i : Nat) : Prop :=
  Stage r k t i fun _ => False

def Boot : Prop :=
  ∀ {r : KernelRun} {k t : Nat} {s : Slot.CPU},
    Run r k t → ServiceGuest r k s → Boundary r k s →
    Stage r k t k fun l => ∃ root u began,
      Live r k t l u ∧ AppWalk.Resting r k {} u ∧
      Code.Supplies root ∧ Decode.Loaded root.external ∧
      Code.Header root u (Main.bootKey r k) (Main.start began) ∧ Code.Prefix .requestHead u [] ∧
      stackPtr root = 0x103feffb8

def Read : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z : Socket} {root s : Slot.CPU} {loop : Main.Loop},
    Run r k t → Live r k t i s → AppWalk.Resting r k z s →
    Code.Header root s (Main.bootKey r k) loop → Code.Prefix .requestHead s [] →
    Stage r k t i fun l => i < l ∧ ∃ (u : Slot.CPU) (xs : Bytes),
      Live r k t l u ∧ AppWalk.Resting r k z u ∧
      Code.Body root u (Main.bootKey r k) loop xs.length ∧ Http.Cpu.At u 0x4a88 ∧
      Resident u.external (Code.Port.requestData.base u) xs ∧ gpr u 13 = 1

structure EnterPost (r : KernelRun) (k t j : Nat) (s : Slot.CPU) : Prop where
  live : Live r k t (j+1) s
  entry : serviceArrival r j ServiceSite.post = true
  close : (AtCall r t → Completed r j t) → Step r k t j

def Request : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z : Socket} {root s : Slot.CPU} {loop : Main.Loop}
      {xs : Bytes},
    Run r k t → Live r k t i s → AppWalk.Resting r k z s →
    Code.Supplies root → Decode.Loaded root.external →
    Code.Body root s (Main.bootKey r k) loop xs.length → Http.Cpu.At s 0x4a88 →
    Resident s.external (Code.Port.requestData.base s) xs → gpr s 13 = 1 →
    Stage r k t i fun j => ∃ caller u,
      let result := History.check loop.history xs
      EnterPost r k t j u ∧ AppWalk.Resting r k z u ∧
      Code.Posting root caller u (Main.bootKey r k) (loop.booked result.1 result.2) result.2

def Post : Prop :=
  ∀ {r : KernelRun} {k t j : Nat} {z : Socket} {root caller s : Slot.CPU}
      {loop : Main.Loop} {wire : Bytes},
    Run r k t → EnterPost r k t j s → AppWalk.Resting r k z s →
    Code.Supplies root → Decode.Loaded root.external →
    Code.Posting root caller s (Main.bootKey r k) loop wire →
    stackPtr root = 0x103feffb8 → Reach (AppWalk.config r k) z →
    Stage r k t j fun l => ∃ u y raw, Live r k t l u ∧ AppWalk.PostReturn s u y raw ∧
      Reach (AppWalk.config r k) y

def Resume : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z y : Socket} {root caller s u : Slot.CPU}
      {loop : Main.Loop} {wire raw : Bytes},
    Run r k t → Live r k t i u → AppWalk.Resting r k z s →
    Code.Posting root caller s (Main.bootKey r k) loop wire → AppWalk.PostReturn s u y raw →
    Stage r k t i fun l => ∃ v, Live r k t l v ∧ AppWalk.Resting r k y v ∧
      Code.Response root v (Main.bootKey r k) loop raw ∧ raw ≠ []

def Reply : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z : Socket} {root s : Slot.CPU}
      {loop : Main.Loop} {raw : Bytes},
    Run r k t → Live r k t i s → AppWalk.Resting r k z s →
    Code.Supplies root → Decode.Loaded root.external →
    Code.Response root s (Main.bootKey r k) loop raw → raw ≠ [] →
    Stage r k t i fun l => ∃ u next, Live r k t l u ∧ AppWalk.Resting r k z u ∧
      Code.Header root u (Main.bootKey r k) next ∧ Code.Prefix .requestHead u []

def Rejected : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {root s : Slot.CPU},
    Run r k t → Live r k t i s → Code.Rejected root s (Main.bootKey r k) → Terminal r k t i

def Invalid : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {root s : Slot.CPU} {book : History.State},
    Run r k t → Live r k t i s → Code.Context root s (Main.bootKey r k) book →
    Http.Cpu.At s 0x4bfd → Terminal r k t i

def Cleanup : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {root s : Slot.CPU} {rc : Nat},
    Run r k t → Visit r k t i s →
    (∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true) →
    Code.Cleaning root s rc → Terminal r k t i

def Exit : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {s : Slot.CPU} {rc : Nat},
    Run r k t → Visit r k t i s →
    (∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true) →
    Code.Exit s rc → Terminal r k t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
