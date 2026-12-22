import Harness.Proofs.Controller.Loaded
import Kernel.Spec.Guarantees.ProcessView.Images

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Elf Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.PageTable
open JobChannel.Startup JobChannel.Controller
variable {img : ByteArray} {ed : Edition} {m : Ram}

private theorem offset_zero (n : Nat) : n + 0 * 56 = n := rfl

private theorem first_header (img : ByteArray) : elfPhOff img 0 = ph img :=
  offset_zero (baU64LE img 32)

private theorem code_range (f : Controller.Layout img ed) (v : Nat) :
    covers (parsePhdr img 0) v ↔ 0x100000000 ≤ v ∧ v < 0x100000c54 := by
  obtain ⟨ty,_,_,addr,_,len⟩ := f.2.1
  simp only [covers,Elf64Phdr.isLoad,parsePhdr,first_header]
  change (baU32LE img (ph img) == 1) = true ∧ baU64LE img (ph img + 16) ≤ v ∧
    v < baU64LE img (ph img + 16) + baU64LE img (ph img + 40) ↔ _
  rw [ty,addr,len]
  exact and_iff_right rfl

private theorem constant_range (f : Controller.Layout img ed) (v : Nat) :
    covers (parsePhdr img 1) v ↔ 0x100001000 ≤ v ∧ v < 0x100001000 + ed.roSize := by
  obtain ⟨ty,_,_,addr,_,len⟩ := f.2.2.1
  change (baU32LE img (ph img+56) == 1) = true ∧ baU64LE img (ph img+56+16) ≤ v ∧
    v < baU64LE img (ph img+56+16) + baU64LE img (ph img+56+40) ↔ _
  rw [ty,addr,len]
  exact and_iff_right rfl

private theorem zero_range (f : Controller.Layout img ed) (v : Nat) :
    covers (parsePhdr img 2) v ↔ 0x100002000 ≤ v ∧ v < 0x1003470a0 := by
  obtain ⟨ty,_,_,addr,_,len⟩ := f.2.2.2.1
  change (baU32LE img (ph img+112) == 1) = true ∧ baU64LE img (ph img+112+16) ≤ v ∧
    v < baU64LE img (ph img+112+16) + baU64LE img (ph img+112+40) ↔ _
  rw [ty,addr,len]
  exact and_iff_right rfl

private theorem stack_header (f : Controller.Layout img ed) (v : Nat) :
    ¬ covers (parsePhdr img 3) v := by
  intro h
  have same : (baU32LE img (ph img+168) == 1) = true := h.1
  rw [f.2.2.2.2] at same
  contradiction

theorem present_iff (f : Controller.Layout img ed) (j : Nat) :
    Present img j ↔ Slot2.pages j = true := by
  have count : elfPhCount img = 4 := f.1
  have size : 0 < ed.roSize ∧ ed.roSize ≤ 4096 := by cases ed <;> exact of_decide_eq_true (by kernel_rfl)
  simp only [Present,Slot2.pages,decide_eq_true_eq,count,USER_VA_BASE]
  constructor
  · rintro (stack | ⟨i,hi,v,h,eq⟩)
    · exact .inr stack
    left
    rcases i with _|_|_|_|i
    · have := (code_range f v).mp h
      omega
    · have := (constant_range f v).mp h
      omega
    · have := (zero_range f v).mp h
      omega
    · exact (stack_header f v h).elim
    · omega
  · rintro (low | stack)
    · right
      rcases j with _|_|j
      · exact ⟨0,by decide,0x100000000,(code_range f _).mpr (by decide),rfl⟩
      · exact ⟨1,by decide,0x100001000,(constant_range f _).mpr (by omega),rfl⟩
      · refine ⟨2,by decide,0x100000000+4096*(j+2),(zero_range f _).mpr ?_,?_⟩ <;> omega
    · exact .inl stack

theorem code_byte (f : Controller.Layout img ed) (load : Loaded m 2 img)
    (i : Nat) (hi : i < 0xc54) :
    userMappedByte m (0x100000000+i) (baByte img (offset img+i)) 2 := by
  have count : elfPhCount img = 4 := f.1
  have hit := load 0 (by omega) (0x100000000+i) ((code_range f _).mpr (by omega))
  have top : ∀ j, 0 < j → j < elfPhCount img → ¬ covers (parsePhdr img j) (0x100000000+i) := by
    intro j lo lt
    rcases j with _|_|_|_|j
    · omega
    · rw [constant_range f]; omega
    · rw [zero_range f]; omega
    · exact stack_header f _
    · omega
  obtain ⟨_,_,_,addr,len,_⟩ := f.2.1
  specialize hit top
  simp only [parsePhdr,first_header] at hit
  rw [addr,len,Nat.add_sub_cancel_left,ite_eq_left hi] at hit
  exact hit

theorem constant_byte (f : Controller.Layout img ed) (load : Loaded m 2 img)
    (i : Nat) (hi : i < ed.roSize) :
    userMappedByte m (0x100001000+i) (baByte img (0x2000+i)) 2 := by
  have count : elfPhCount img = 4 := f.1
  have size := (fragmentsFit ed).2.2
  have hit := load 1 (by omega) (0x100001000+i) ((constant_range f _).mpr (by omega))
  have top : ∀ j, 1 < j → j < elfPhCount img → ¬ covers (parsePhdr img j) (0x100001000+i) := by
    intro j lo lt
    rcases j with _|_|_|_|j
    · omega
    · omega
    · rw [zero_range f]; omega
    · exact stack_header f _
    · omega
  have addr : (parsePhdr img 1).pVaddr = 0x100001000 := f.2.2.1.2.2.2.1
  have len : (parsePhdr img 1).pFilesz = ed.roSize := f.2.2.1.2.2.2.2.1
  have off : (parsePhdr img 1).pOffset = 0x2000 := f.2.2.1.2.2.1
  specialize hit top
  dsimp only at hit
  rw [addr,len,off,Nat.add_sub_cancel_left,ite_eq_left hi] at hit
  exact hit

end JobChannel.HTTPS.Agent.ProcessCore
