import Kernel.Proofs.FsSyscallPutPrepare

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {x : View} {o : BitVec 32} {p : Nat} {U : Fin 4 → Prop}

theorem avoid_pipeField {n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 12) :
    Avoids ReleaseAll (Write.store (pipeField p off) v).journal := by
  have eq := pipeField_toNat (i := p) (off := off) (by omega)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro q hq (⟨k,role⟩ | ⟨r,_,used⟩)
    · have := k.isLt
      unfold Window at hq role
      omega
    · have := r.isLt
      unfold BootRow Window at hq used
      omega

theorem avoid_pipeRow {n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 20) (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Avoids (ReleaseP U) (Write.store (pipeField p off) v).journal := by
  have eq := pipeField_toNat (i := p) (off := off) (by omega)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro q hq (⟨k,role⟩ | ⟨r,hr,used⟩)
    · have := k.isLt
      unfold Window at hq role
      omega
    · by_cases same : r.val = p
      · exact out r same hr
      · have := r.isLt
        unfold BootRow Window at hq used
        omega

theorem avoid_used {v : BitVec 32} (hp : p < 16) (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Avoids (ReleaseP U) (Write.store (pipeField p 0) v).journal := by
  have eq := pipeField_toNat (i := p) (off := 0) (by omega)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro q hq (⟨k,role⟩ | ⟨r,hr,used⟩)
    · have := k.isLt
      unfold Window at hq role
      omega
    · by_cases same : r.val = p
      · exact out r same hr
      · have := r.isLt
        unfold BootRow Window at hq used
        omega

theorem reset_unused (m : Ram) (hp : p < 4) : ¬ UsedAt (reset m p) ⟨p,hp⟩ := by
  intro used
  have h : count (reset m p) p 0 = 1 := (used_count (reset m p) ⟨p,hp⟩).mp used
  unfold count at h
  have a := pipeField_toNat (i := p) (off := 0) (by omega)
  have b := pipeField_toNat (i := p) (off := 12) (by omega)
  unfold reset at h
  rw [load_apart _ (by omega) (by omega) (by omega),
    memLoad_memStore_same _ _ _ (by decide) (by decide)] at h
  exact absurd h (by decide)

theorem reset_out {m : Ram} (keep : ∀ q, U q → UsedAt (reset m p) q) :
    ∀ q : Fin 4, q.val = p → ¬ U q := by
  intro q eq hq
  subst eq
  exact reset_unused m q.isLt (keep q hq)

theorem resetWordsAvoid (hp : o.toNat < 16) (pc : x.pc = 0x2022a2)
    (base : x.regs[0] = o.setWidth 64 * 4120#64) (out : ∀ q : Fin 4, q.val = o.toNat → ¬ U q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 1 x (fun y => y.pc = 0x2022ad ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (pipeField o.toNat 12) 0#64) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip2022a2 rfl unchanged) with [base,head_ea]
  · exact pipe hp (by decide)
  · exact avoid_pipeRow hp (by decide) (by decide) out
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

theorem freeWriterAvoid (hp : o.toNat < 16) (pc : x.pc = 0x20224f)
    (base : x.regs[0] = o.setWidth 64 * 4120#64)
    (keep : ∀ q, U q → UsedAt (reset x.ram o.toNat) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 3 x (PipeExit x (reset x.ram o.toNat)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip20224f rfl unchanged) with [Fork.storeImm32,base,used_ea]
  · exact pipe hp (by decide)
  · exact avoid_used hp (reset_out keep)
  refine AvoidCert.jump (mark _ _ ip202259 rfl unchanged) 0x2022a2 (by decide +kernel) (by decide) rfl ?_
  apply (resetWordsAvoid hp rfl (by exact base) (reset_out keep)).weaken
  rintro y ⟨out,regs,ram⟩
  exact ⟨out,by rw [regs]; exact .refl _ _,ram⟩

theorem freeReaderAvoid (hp : o.toNat < 16) (pc : x.pc = 0x202295)
    (base : x.regs[0] = o.setWidth 64 * 4120#64)
    (keep : ∀ q, U q → UsedAt (reset x.ram o.toNat) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) 3 x (PipeExit x (reset x.ram o.toNat)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202295 rfl unchanged) with [base,used_ea]
  slot_avoid_step (mark _ _ ip20229c rfl unchanged) with [Fork.storeImm32,used_ea]
  · exact pipe hp (by decide)
  · exact avoid_used hp (reset_out keep)
  apply (resetWordsAvoid hp rfl (by simp [base]) (reset_out keep)).weaken
  rintro y ⟨out,regs,ram⟩
  refine ⟨out,?_,ram⟩
  intro k hk free
  rw [regs]
  have ne : 1 ≠ k := fun e => free (by simp [e])
  simp [ne]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
