import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessToolsFrames

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Kernel.Spec.Elf Kernel.Spec.Guarantees.ProcessView
open JobChannel.Startup ToolsShared Harness.Spec.Runtime
open Harness.Spec.Headline
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j t l : Nat} {p q : Fin 16} {s : CPU}

theorem copied (here : At r j p s) (maps : Mappings (r.state j) p)
    (backed : ∀ a, (c6iMetalLayout.slotRange p).contains a →
      (PhysicalMemory.read (fsRam r j) a).isSome)
    (copy : Images.CopiedWindow (r.state j) (r.state l) p q) :
    Mappings (r.state l) q ∧
    ∀ a : BitVec 64, Window.IsMapped pages a.toNat →
      PhysicalMemory.read (fsRam r l) (KernelRamfs.userByte q a 0) =
        PhysicalMemory.read s.external a := by
  have both (a : BitVec 64) (live : Window.IsMapped pages a.toNat) :
      userByteAddress (fsRam r l) q a.toNat true (KernelRamfs.userByte q a 0) ∧
      PhysicalMemory.read (fsRam r l) (KernelRamfs.userByte q a 0) =
        PhysicalMemory.read s.external a := by
    have walk := maps a live
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp (backed _ (userByteAddress_in_slot walk))
    have low : USER_VA_BASE ≤ a.toNat := live.1
    have high : a.toNat < USER_VA_BASE + userWindowSize := live.2.1
    have eq := copy (a.toNat-USER_VA_BASE) (by omega) b
    rw [Nat.add_sub_of_le low] at eq
    have hit := eq.mp ⟨true,_,walk,read⟩
    rw [← here.ram _ live,read,KernelRamfs.userByte,Nat.add_zero]
    exact hit
  exact ⟨fun a ha => (both a ha).1,fun a ha => (both a ha).2⟩

def childGuest (s : CPU) (r : KernelRun) (l : Nat) : CPU :=
  { s with GPR := (r.state l).cpu.GPR, RIP := (r.state l).cpu.RIP }

end JobChannel.HTTPS.Agent.ProcessTools
