import Kernel.Proofs.Loop
import Kernel.Proofs.SlotMap

namespace Kernel.Proofs.Direct.HighCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Staged (m r : Ram) (slot : Fin 16) (va d : Addr) (n : Nat) : Prop :=
  ∀ i, i < n → ∃ v, peek r (d+bump i) = some v ∧ userMappedByte m (va.toNat+i) v slot

namespace Staged
variable {m r u : Ram} {slot : Fin 16} {va a d sp ret : Addr} {off len n : Nat}
variable {x y : View} {writable : Bool}

theorem empty : Staged m r slot va d 0 :=
  fun _ hi => False.elim (Nat.not_lt_zero _ hi)

theorem frame (h : Staged m r slot va d n) (fit : d.toNat+n ≤ 2^64)
    (fr : Frame (Window d.toNat n) r u) : Staged m u slot va d n := by
  intro i hi
  have wt : Window d.toNat n (d+bump i) := by
    unfold Window bump
    rw [addr_sum _ _ (by omega)]
    omega
  rw [fr _ wt]
  exact h i hi

theorem source (h : Staged r u slot va d n) (tree : SlotMap.Holds m slot)
    (tables : Frame (c6iMetalLayout.slotTables slot).contains m r)
    (data : Frame (c6iMetalLayout.slotRange slot).contains m r) : Staged m u slot va d n := by
  intro i hi
  obtain ⟨v,get,w,p,map,byte⟩ := h i hi
  refine ⟨v,get,w,p,?_,(data p (userByteAddress_in_slot map)).symm.trans byte⟩
  have same : walkUserVa r (c6iMetalLayout.slotPml4 slot) (va.toNat+i) =
      walkUserVa m (c6iMetalLayout.slotPml4 slot) (va.toNat+i) :=
    tree.walk_frame tables _ _ _ _
  unfold userByteAddress at map ⊢
  rw [same] at map
  exact map

variable {lm : KernelLinkMap} {art : KernelArtifact} {w : InitialWorld}
  {s : TraceStates} {o : TraceEvents} {j k rank id : Nat} {f : ByteArray}

end Staged
end Kernel.Proofs.Direct.HighCopy
