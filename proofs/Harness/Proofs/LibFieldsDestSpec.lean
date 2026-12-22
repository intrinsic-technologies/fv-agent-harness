import Harness.Proofs.LibFieldsStoreSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open Kernel.Spec.Guarantees.ProcessView (Call)
open Kernel.Spec.Machine (gpr)
open _root_.Harness.Spec.Headline (serviceUser mbedCode)
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Spec.ServiceSlot (Word SlotCPU pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)

def Destination (s : SlotCPU) (P : Word → Nat → Prop) : Prop :=
  (gpr s 0 = 0 → P (gpr s 6) (gpr s 2).toNat) ∧
  (gpr s 0 = 32 → P (gpr s 6) 16) ∧
  (gpr s 0 = 33 ∨ gpr s 0 = 35 → P (gpr s 7) (gpr s 6).toNat)

def HeapSpan (s : SlotCPU) (ptr : Word) (n : Nat) : Prop :=
  0 < n → ∀ p, (Object.handshake p).current s →
    ∀ off ∈ (Object.handshake p).tracked,
      ptr.toNat + n ≤ p.toNat + off ∨ p.toNat + off + 8 ≤ ptr.toNat

def IssueRange (r : KernelRun) (u : Nat) (q : Word) (n : Nat) : Prop :=
  0 < n → q.toNat + n ≤ 0x100060130 ∨ 0x100160390 ≤ q.toNat ∨
    (gpr (slotCpu r u) 0 = 33 ∧ ∃ j, j+1 ≤ u ∧
      serviceUser r j = true ∧ serviceUser r (j+1) = true ∧
      mbedCode (slotCpu r j).RIP ∧ (slotCpu r (j+1)).RIP = pcAt 0x121f ∧
      (gpr (slotCpu r (j+1)) 6).toNat ≤ q.toNat ∧
      q.toNat + n ≤ (gpr (slotCpu r (j+1)) 6).toNat + (gpr (slotCpu r (j+1)) 2).toNat ∧
      ∀ w, j+1 ≤ w → w ≤ u → serviceUser r w = true →
        (slotCpu r w).RIP.toNat < 0x100004c6e)

def HeapIssue (r : KernelRun) (j : Nat) : Prop :=
  Call large r.state 0 j → Destination (slotCpu r j)
    (fun q n => HeapSpan (slotCpu r j) q n ∧ IssueRange r j q n)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
