import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Window.Range

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

open Kernel.Spec.Elf

theorem validated {img : ByteArray} (ok : ValidUserElf img) {r : Block}
    (m : r ∈ blocks img) : r.inside := by
  rcases List.mem_cons.mp m with eq | mem
  · subst r; unfold Block.inside; decide
  obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp mem
  rcases ok with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,loads,_⟩
  have check := (loads i (List.mem_range.mp hi)).2.2
  dsimp only [loadBlock] at eq
  split at eq <;> try contradiction
  rename_i file
  cases eq
  have range := (check file).2.2.2
  exact ⟨range.1,Nat.le_trans range.2.2 (show USER_MMAP_BASE ≤ startVA+extent by decide)⟩

theorem covered {img : ByteArray} (ok : ValidUserElf img) {r : Block}
    (m : r ∈ blocks img) : Span (initial img) r.start r.length := by
  obtain ⟨lo,hi⟩ := validated ok m
  intro j lt
  refine ⟨by omega,by omega,?_⟩
  apply List.any_eq_true.mpr
  exact ⟨r,m,by simp only [Block.overlaps,decide_eq_true_eq]; omega⟩

theorem loaded {img : ByteArray} (ok : ValidUserElf img) {i : Nat}
    (valid : i < baU16LE img 56) (load : baU32LE img (ph img+i*56) = 1) :
    Span (initial img) (baU64LE img (ph img+i*56+16)) (baU64LE img (ph img+i*56+40)) := by
  apply covered ok (r := ⟨baU64LE img (ph img+i*56+16),baU64LE img (ph img+i*56+40)⟩)
  exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i,List.mem_range.mpr valid,
    by simp [loadBlock,load]⟩)

end JobChannel.Startup.Window
