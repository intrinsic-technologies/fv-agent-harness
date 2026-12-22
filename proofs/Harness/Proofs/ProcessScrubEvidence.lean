import Harness.Proofs.ProcessScrubSpec
import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ServiceObservableScrub

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Kernel.Spec.Machine Kernel.Spec.Guarantees
open JobChannel.Controller (Edition)
open JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio (Projection)
open X86.Machine (PhysicalMemory)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

abbrev AtVisits (claim : KernelRun → Nat → Nat → Prop) : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ k t, FirstUser r.state k →
    k ≤ t → r.Covered t → TlsLibraryContractAt r t → claim r k t

def Launches : Prop :=
  AtVisits fun r k t =>
    ∀ a, k ≤ a → a < t → serviceArrival r a ServiceSite.pageConsumed = true →
      ∃ root s u : SlotCPU, Code.Launched root s u (Slot.pageOf r k) (r.world.payload 3) ∧
        Projection (slotCpu r (a+1)) u

def Wiping (r : KernelRun) (a j : Nat) : Prop :=
  ∃ i, a < i ∧ i < j ∧ serviceArrival r i ServiceSite.erase = true ∧
    gpr (r.state (i+1)).cpu 7 = access

def Footprints : Prop :=
  AtVisits fun r k t =>
    ∀ a, k ≤ a → a < t → serviceArrival r a ServiceSite.pageConsumed = true →
      ∀ j, a < j → j < t → ∀ x : Word, Code.sensitive x.toNat →
        PhysicalMemory.read (slotCpu r (j+1)).external x ≠
          PhysicalMemory.read (slotCpu r j).external x →
        (dstAddr.toNat ≤ x.toNat ∧ x.toNat < dstEnd) ∧ Wiping r a j

def AtCall (r : KernelRun) (t : Nat) : Prop :=
  let s := slotCpu r t
  serviceUser r t = true ∧ memLoad s.external s.RIP 16 = 0x050f ∧
    ((gpr s 0 = 0 ∨ gpr s 0 = 1) ∨ gpr s 0 = 25)

def Scratch (s : SlotCPU) : Prop :=
  Resident s.external inBuf (List.replicate 16396 0) ∧
  Resident s.external lineBuf (List.replicate 8193 0) ∧ ZeroArena s.external

def PostReturns : Prop :=
  AtVisits fun r k t => AtCall r t →
    ∀ i, k ≤ i → i < t → serviceArrival r i ServiceSite.post = true →
    ∃ j, i < j ∧ j < t ∧ serviceArrival r j ServiceSite.postResume = true ∧
      ∃ s u : SlotCPU, Projection (slotCpu r (i+1)) s ∧ Projection (slotCpu r (j+1)) u ∧
        Resident u.external (localBase s) (List.replicate 1408 0) ∧ Scratch u

def Pipe (r : KernelRun) (a t : Nat) (s : SlotCPU) : Prop :=
  ∃ (p : Code.Port) (before : SlotCPU), s.RIP = pcAt p.site ∧
    Code.Port.Args p before s ∧ p.Safe before ∧ p.used before < (p.limit before).toNat ∧
    (p = .failure → Resident s.external access (List.replicate accessSize 0)) ∧
    (p ≠ .failure → ¬ Wiping r a t)

def Calls : Prop :=
  AtVisits fun r k t => AtCall r t →
    ∃ a, k ≤ a ∧ a < t ∧ serviceArrival r a ServiceSite.pageConsumed = true ∧
    ∃ s : SlotCPU, Projection (slotCpu r t) s ∧ Scratch s ∧
      (Pipe r a t s ∨ ∃ rc, Code.Exit s rc)

end Harness.Proofs.ProcessScrub
