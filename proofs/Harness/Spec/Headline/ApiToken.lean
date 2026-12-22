import Harness.Spec.Headline.Conversation
import Harness.Spec.Tools.Observable

set_option autoImplicit false

namespace Harness.Spec.Headline
open Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf
open JobChannel.HTTPS.Agent
open JobChannel (Bytes)

variable [deployment : Deployment]

/-- File identity is determined by the inode even if a descriptor was inherited
or obtained through a different path. The check is at entry to read or readv. -/
def TokenDescriptorRead (r : KernelRun) (j : Nat) (p : Fin 16) : Prop :=
  Transport.entered Runtime.large r.state j p ∧
  ((r.state j).cpu.GPR[0] = 0 ∨ (r.state j).cpu.GPR[0] = 2) ∧
  ∃ o, ProcessView.Files.File (r.state j) p (r.state j).cpu.GPR[7].toNat o
      KernelRamfs.INO_HOST_KEY ∧ KernelRamfs.kind (fsRam r j) o = 1

/-- With a writable destination, the service gets the complete boot file on
its next return to user mode. A file outside the allowed size range cannot
produce a successful byte count. This does not require eventual scheduling. -/
def ServiceTokenRead (r : KernelRun) (t : Nat) : Prop :=
  ∀ j < t, ProcessView.Call Runtime.large r.state 0 j → ProcessView.nr r.state j = 36 →
    (∀ d < 1024, ∃ p, userByteAddress (r.state j).cpu.external 0
      ((r.state j).cpu.GPR[7].toNat + d) true p) →
    ∀ l ≤ t, ProcessView.Next r.state 0 j l →
      let file := r.world.payload 3
      let n := (r.state l).cpu.GPR[0].toNat
      ((1 ≤ n ∧ n ≤ 1024) ↔ (1 ≤ file.size ∧ file.size ≤ 1024)) ∧
      ((1 ≤ file.size ∧ file.size ≤ 1024) → n = file.size ∧
        ∀ d, d < file.size → userMappedByte (r.state l).cpu.external
          ((r.state j).cpu.GPR[7].toNat + d) (baByte file d) 0)

/-- The only token accepted at startup is the entire payload of inode 3,
named /secret/api_token. The network page carries no second credential.
No descriptor can be used to read the file. The dedicated call returns EPERM
to every caller other than the service, including descendants of tools. -/
def ApiTokenAccess (r : KernelRun) (k t : Nat) : Prop :=
  ((r.state k).cpu.CPL = 3 →
    ∀ token : Bytes, ServiceElf.Main.bootKey r k = some token →
      token = (r.world.payload 3).data.toList ∧ Page.validToken (r.world.payload 3) = true ∧
      let page := Kernel.Spec.Platform.ramReadBytes
        (r.state k).cpu.external Kernel.Spec.PageTable.privatePage.base 4096
      page = Page.layout Page.absent (Page.card page)) ∧
  (∀ j < t, ∀ p, ¬ TokenDescriptorRead r j p) ∧
  (∀ j < t, ∀ p, Transport.entered Runtime.large r.state j p →
    (r.state j).cpu.GPR[0] = 36 → p ≠ 0 →
    ∀ l ≤ t, ProcessView.Next r.state p j l → (r.state l).cpu.GPR[0] = 0xffffffffffffffff) ∧
  ServiceTokenRead r t

end Harness.Spec.Headline
