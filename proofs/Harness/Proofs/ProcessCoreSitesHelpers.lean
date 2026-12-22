import Harness.Proofs.ProcessCoreWidth
import Harness.Proofs.ProcessCoreSitesGroups
import X86Proofs.Lift.Footprint

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace JobChannel.HTTPS.Agent.ProcessCore.Sites
open X86.Machine JobChannel.Startup JobChannel.Controller
open JobChannel.Broker.Linked.Binary
open _root_.Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {off : Nat} {bytes other : List UInt8}

/-- An instruction fetch is entirely below the read-only task data. -/
private theorem sameInstructions (ed ed' : Edition) (same : ed.isCompact = ed'.isCompact)
    (i : Nat) : Compiled.rawAt ed i = Compiled.rawAt ed' i := by
  unfold Compiled.rawAt
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  have small := Compiled.width_lt (off := i) (by omega)
  have bound : Compiled.width i < 16 := Nat.mod_lt _ (by decide)
  have outside : ¬ 0x2000 ≤ 0x1000 + (i + j) := by omega
  simp only [Built.atOffset, outside, false_and, ite_false]
  cases ed <;> cases ed' <;> first | rfl | contradiction

theorem At.both (a : AtBytes off bytes) (b : AtBytes off other)
    (compactBytes : Compiled.rawAt .primeCounting off = bytes := by kernel_rfl)
    (extendedBytes : Compiled.rawAt .tokenDenial off = other := by kernel_rfl) : At off := by
  intro ed
  cases ed with
  | compact t => rw [sameInstructions (.compact t) .primeCounting rfl off, compactBytes]; exact a
  | extended t => rw [sameInstructions (.extended t) .tokenDenial rfl off, extendedBytes]; exact b

theorem At.same (a : AtBytes off bytes)
    (compactBytes : Compiled.rawAt .primeCounting off = bytes := by kernel_rfl)
    (extendedBytes : Compiled.rawAt .tokenDenial off = bytes := by kernel_rfl) : At off :=
  At.both a a compactBytes extendedBytes

theorem AtBytes.preserving {forms : FormFamily} (transport : SlotTransportFor forms)
    (site : ∀ (home : Window.Home) (live : Window.Present) (phys : Bindings) (s : Virtual.Cpu home live),
      s.RIP = pcAt off → Compiled.Access off s →
      (bytes = [0xc3] → (X86Proofs.stackTop s).toNat < Virtual.ceiling) →
      forms Slot3.profile phys (Compiled.incoming (pcAt off)).getLsbD
        s bytes (Compiled.incoming (pcAt off)).getLsbD)
    (flow : Compiled.Covers (Compiled.incoming (pcAt off)) (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) : AtBytes off bytes :=
  fun home live phys s ip access target =>
    ⟨forms, _, transport, site home live phys s ip access target, fun _ bit => flow.bit bit⟩

theorem outputBit {i : Nat} (bit : (Compiled.outgoing off).getLsbD i = true)
    (flow : Compiled.Covers 0x8c1 (Compiled.outgoing off) := by
      unfold JobChannel.Controller.Compiled.Covers; kernel_rfl) :
    i = 0 ∨ i = 6 ∨ i = 7 ∨ i = 11 := by
  have status := flow.bit bit
  by_cases lt : i < 64
  · have inside : ∀ j : Fin 64, (0x8c1 : BitVec 64).getLsbD j.val = true →
        j.val = 0 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 11 := by decide
    exact inside ⟨i,lt⟩ status
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)] at status
    contradiction

theorem Group.append {xs ys : List Nat} (a : Group xs) (b : Group ys) : Group (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

end JobChannel.HTTPS.Agent.ProcessCore.Sites
