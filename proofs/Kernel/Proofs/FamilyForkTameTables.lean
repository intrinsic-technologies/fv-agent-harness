import Kernel.Proofs.FamilyForkTameStores

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.UserImage (SmallRegs LargeRegs ChunkRegs LargeWords clearAt flat flat_apart
  hugePages hugePages_bound publishSmall publishLarge huge_guard)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem highKept {a : Addr} {n : Nat} {w : BitVec n}
    (lo : 0x1c10000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x2090000) :
    Avoids Kernel.Proofs.Direct.SlotModel.ForkTame.ForkSet (Write.store a w).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Window at hp
    rcases hit with (role | files) | pid | passive
    · have := Kernel.Proofs.Registry.role_below role
      omega
    · have := Kernel.Proofs.Registry.file_bounds files
      omega
    · unfold Window at pid
      omega
    · have := passive.zone
      omega

theorem flatBounds (d : Fin 16) {p j : Nat} (hp : p = 3 ∨ p = 35) (hj : j < 16384) :
    0x1c10000 ≤ (flat d p j).toNat ∧ (flat d p j).toNat + 8 ≤ 0x2090000 := by
  rw [Kernel.Proofs.Direct.UserImage.flat_cell]
  obtain ⟨eq,hi⟩ := Kernel.Proofs.Direct.SlotMap.cell_geometry d (p := p + j/512) (by omega)
    (Kernel.Proofs.Direct.UserImage.col j)
  have lo := (Kernel.Proofs.Direct.BootPT.slot_bounds d).1
  omega

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.SmallRegs.test
    (r : SmallRegs s d i x) (ne : s ≠ d) (hi : i < 16384)
    (pc : x.pc = 0x20bc73) (w : WordAt x.ram (flat s 3 i) v)
    (target : Addr) (branch : ∀ af, (if condHolds 4#4 (testSpec af (v.setWidth 8) 1#8)
      then 0x20bc60#64 else 0x20bc86#64) = target) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 4 x (fun y => y.pc = target ∧ SmallRegs s d i y ∧
      y.regs[6] = v ∧ y.ram = clearAt x.ram d 3 i) := by
  have dest := flat_valid d (.inl rfl) hi
  have bd := flatBounds d (.inl rfl) hi
  have src : Inside Inputs (flat s 3 i) 8 := (flat_valid s (.inl rfl) hi).mono fun _ => Workspace.input
  have rd := (w.past _ 0#64 (flat_apart ne (.inl rfl) hi)).read
  unfold flat at dest src rd bd
  apply AvoidCert.atPc pc
  tame_step ip20bc73 with [r.src,r.dst,r.index,scaled]
  all_goals try (slot_guard []; done)
  all_goals try exact highKept bd.1 (by omega)
  tame_step ip20bc7c with [r.src,r.dst,r.index,scaled]
  all_goals try (slot_guard []; done)
  tame_step ip20bc80 with [PrepCert.Form.testByteX]
  refine AvoidCert.jcc (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bc84 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x20bc60 0x20bc86 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  · rw [rd]; exact branch _
  all_goals simp [r.sp,r.bp,r.base,r.src,r.dst,r.limit,r.index,rd]

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.SmallRegs.publish
    (r : SmallRegs s d i x) (hi : i < 16384) (pc : x.pc = 0x20bc9b) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 4 x (fun y => y.pc = 0x20bc60 ∧ SmallRegs s d i y ∧
      y.ram = publishSmall x.ram d i) := by
  have dest := flat_valid d (.inl rfl) hi
  have bd := flatBounds d (.inl rfl) hi
  unfold flat at dest bd
  apply AvoidCert.atPc pc
  tame_step ip20bc9b with [r.dst,r.index,r.base,scaled]
  all_goals try (slot_guard []; done)
  tame_step ip20bc9e with [r.dst,r.index,r.base,scaled]
  all_goals try (slot_guard []; done)
  tame_step ip20bca2 with [r.dst,r.index,r.base,scaled]
  all_goals try (slot_guard []; done)
  all_goals try exact highKept bd.1 (by omega)
  refine AvoidCert.jump (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bca7 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x20bc60 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [r.dst,r.index,r.base,r.sp,r.bp,r.src,r.limit,publishSmall,flat]

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.LargeRegs.guard
    (r : LargeRegs s d i x) (hi : i < 16384) (pc : x.pc = 0x20bd03) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 3 x (fun y => y.pc = (if i < hugePages s then 0x20bd10 else 0x20bcf0) ∧
      LargeRegs s d i y ∧ y.ram = clearAt x.ram d 35 i) := by
  have dest := flat_valid d (.inr rfl) hi
  have bd := flatBounds d (.inr rfl) hi
  unfold flat at dest bd
  apply AvoidCert.atPc pc
  tame_step ip20bd03 with [r.dst,r.index,r.limit,scaled]
  all_goals try (slot_guard []; done)
  all_goals try exact highKept bd.1 (by omega)
  tame_step ip20bd0b with [r.dst,r.index,r.limit,scaled]
  refine AvoidCert.jcc (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bd0e rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x20bcf0 0x20bd10 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  exact ⟨huge_guard s hi,⟨r.sp,r.bp,r.base,r.src,r.dst,r.limit,r.index⟩,rfl⟩

theorem _root_.Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.ChunkRegs.publish
    (r : ChunkRegs s d i 512 x) (hi : i < 16384)
    (pc : x.pc = 0x20bd61) (w : LargeWords s d x.ram) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCert 6 x (fun y => y.pc = 0x20bcf0 ∧ LargeRegs s d i y ∧
      y.ram = publishLarge x.ram d i) := by
  have bp : x.regs[5] = 0x123feb0#64 := r.bp
  have dst := flat_valid d (.inr rfl) hi
  have bd := flatBounds d (.inr rfl) hi
  have remain := w.publish hi
  have src := remain.src
  have limit := remain.limit
  unfold publishLarge flat at src limit
  unfold flat at dst bd
  apply AvoidCert.atPc pc
  tame_step ip20bd61 with [bp,w.dst,r.base,r.index,scaled]
  all_goals try (slot_guard [bp,w.dst,r.base,r.index,scaled]; done)
  tame_step ip20bd68 with [bp,w.dst,r.base,r.index,scaled]
  all_goals try (slot_guard [bp,w.dst,r.base,r.index,scaled]; done)
  tame_step ip20bd6c with [bp,w.dst,r.base,r.index,scaled]
  all_goals try (slot_guard [bp,w.dst,r.base,r.index,scaled]; done)
  all_goals try exact highKept bd.1 (by omega)
  tame_step ip20bd70 with [bp,r.index,scaled,src,limit]
  all_goals try (slot_guard [bp,r.index,scaled,src,limit]; done)
  tame_step ip20bd74 with [bp,r.index,scaled,src,limit]
  all_goals try (slot_guard [bp,r.index,scaled,src,limit]; done)
  refine AvoidCert.jump (Kernel.Proofs.Direct.SlotModel.ForkTame.mark _ _ ip20bd78 rfl Kernel.Proofs.Registry.PC.Mx.unchanged)
    0x20bcf0 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [r.sp,bp,r.index,r.dst,publishLarge,flat]

end UserImage
end Kernel.Proofs.Direct.SlotModel
