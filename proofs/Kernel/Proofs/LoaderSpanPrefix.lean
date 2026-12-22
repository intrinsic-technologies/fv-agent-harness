import Kernel.Proofs.LoaderSpanMemory
import Kernel.Proofs.World
import Kernel.Spec.GrubBoot.Preparation

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {l : Loader} {orig m r : Ram} {a : Addr} {n : Nat}

theorem initial (w : InitialWorld) (l : Loader) (m : Ram) : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l m m :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => .inl rfl⟩

theorem trans (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig m) (k : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l m r) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig r := by
  refine ⟨fun p out clean => (k.1 p out clean).trans (h.1 p out clean), ?_⟩
  intro p out source
  rcases k.2 p out source with same | zero
  · rw [same]
    exact h.2 p out source
  · exact .inr zero

theorem of_frame (hf : Frame (fun p => ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m r) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l m r :=
  ⟨fun p out _ => hf p out, fun p out _ => .inl (hf p out)⟩

theorem transfer (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig m)
    (hf : Frame (fun p => ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m r) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig r :=
  trans h (of_frame hf)

def Allowed (w : InitialWorld) (l : Loader) (p : Addr) (b : UInt8) : Prop :=
  DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∨ (ScrubSourceByte w l p ∧ b = 0)

theorem write (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig m) {b : UInt8} (ok : Allowed w l a b) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig (PhysicalMemory.write m a b) := by
  apply trans h
  constructor
  · intro p out clean
    change peek _ _ = peek _ _
    rw [peek_write, ite_eq_right]
    intro eq
    subst p
    exact ok.elim out (fun src => clean src.1)
  · intro p out source
    change peek _ _ = peek _ _ ∨ peek _ _ = _
    rw [peek_write]
    split
    · rename_i eq
      subst p
      exact .inr (congrArg some ((Or.resolve_left ok out).2))
    · exact .inl rfl

theorem fold (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig m) (a : Addr) (f : Nat → UInt8)
    (items : List Nat) (ok : ∀ i ∈ items, Allowed w l (a + BitVec.ofNat 64 i) (f i)) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig (items.foldl (fun r i =>
      PhysicalMemory.write r (a + BitVec.ofNat 64 i) (f i)) m) := by
  induction items generalizing m with
  | nil => exact h
  | cons i items ih =>
    exact ih (write h (ok i (.head _))) (fun j hj => ok j (.tail _ hj))

theorem store (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig m) (a : Addr) (v : BitVec n)
    (ok : ∀ i, i < n / 8 → Allowed w l (a + BitVec.ofNat 64 i) (storedByte v i)) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig (memStore m a v) :=
  fold h a (storedByte v) (List.range (n / 8)) (fun i hi => ok i (List.mem_range.mp hi))

theorem write_zeros (h : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig m) (a : Addr) (count : Nat)
    (ok : ∀ i, i < count → DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w (a + BitVec.ofNat 64 i) ∨
      ScrubSourceByte w l (a + BitVec.ofNat 64 i)) :
    PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l orig (ramWriteZeros m a count) := by
  rw [writeZeros_eq, ← put_range, BitVec.ofNat_toNat]
  exact fold h a (fun _ => 0) _ (fun i hi =>
    (ok i (List.mem_range.mp hi)).imp_right (fun hs => ⟨hs,rfl⟩))

end Kernel.Proofs.Direct.LoaderSpan
