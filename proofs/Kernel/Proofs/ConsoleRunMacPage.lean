import Kernel.Proofs.ConsoleRunMacSelect
import Kernel.Proofs.ConsoleRunChanged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter EntryRestore EntryRestore.Rep
open Kernel.Spec.PageTable (privatePage)
open PageStore (dst)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {n : Nat} {b c : PlatformState}
  {mac : MacAddr} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem fieldsOutside (hw : Direct.valid w) (p : Addr) (hp : Report.NicFields p) :
    OutsidePage w p := by
  refine ⟨?_,(Report.fieldsStable hw p hp).1⟩
  change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
  unfold Report.NicFields Window at hp
  omega

def versioned (q : Nat) : UInt8 := if 0 = q then 1 else 0

def MacAt (mac : MacAddr) (up : Bool) (n : Nat) (b : PlatformState) : Prop :=
  ∀ q < 4096, peek b.cpu.external (dst q) = some
    (if 1056 ≤ q ∧ q < 1056+n then deviceByte mac up (q-1056) else versioned q)

omit [Kernel.Proofs.NetworkConfig] in
theorem MacAt.start (zero : ∀ p, privatePage.contains p → peek b.cpu.external p = some 0)
    (update : Changed w 0 1 b c) : MacAt mac up 0 c := by
  intro q hq
  rw [update.page q hq,zero _ ((Wipe.page_area _).mp (PageStore.inside hq)),
    ite_eq_right (by omega : ¬ (1056 ≤ q ∧ q < 1056+0)),versioned]
  by_cases eq : 0 = q
  · rw [ite_eq_left eq,ite_eq_left eq]
  · rw [ite_eq_right eq,ite_eq_right eq]

omit [Kernel.Proofs.NetworkConfig] in
theorem MacAt.next (h : MacAt mac up n b)
    (update : Changed w (1056+n) (deviceByte mac up n) b c) :
    MacAt mac up (n+1) c := by
  intro q hq
  rw [update.page q hq,h q hq]
  by_cases eq : 1056+n = q
  · rw [ite_eq_left eq,ite_eq_left (by omega : 1056 ≤ q ∧ q < 1056+(n+1)),
      show q - 1056 = n from by omega]
  · rw [ite_eq_right eq]
    by_cases lo : 1056 ≤ q ∧ q < 1056+n
    · rw [ite_eq_left lo,ite_eq_left (by omega : 1056 ≤ q ∧ q < 1056+(n+1))]
    · rw [ite_eq_right lo,ite_eq_right (by omega : ¬ (1056 ≤ q ∧ q < 1056+(n+1)))]

omit [Kernel.Proofs.NetworkConfig] in
theorem MacAt.frame (h : MacAt mac up n b) (hw : Direct.valid w)
    (fr : Frame (Resume.StableByte w) b.cpu.external c.cpu.external) : MacAt mac up n c :=
  fun q hq => (fr _ (Wipe.stable (PageStore.inside hq) hw)).trans (h q hq)

end Kernel.Proofs.Direct.Console.Payload
