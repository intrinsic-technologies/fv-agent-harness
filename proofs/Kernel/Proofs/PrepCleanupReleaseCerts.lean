import Kernel.Proofs.PrepCleanupJournal
import Kernel.Proofs.ProcessRunClose

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.ProcessRun (entryAddr fieldAddr field_nat)
open Direct.SlotModel.ProcessRun
open Kernel.Proofs.KernelObjects.Proc (inodeRefs inodeRefs_toNat)
open Direct.SlotModel.FsRecovery.Close (Room)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem awayKept {a : Addr} {n : Nat} {v : BitVec n} (hi : a.toNat + n/8 ≤ 0x62a9c6)
    (away : ∀ p, Window a.toNat (n/8) p → ¬ kept p) : Avoids kept (Write.store a v).journal := by
  refine .store (.store ?_ ?_) away (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega

theorem exitAreaWord {a : Addr} (area : ExitArea a) (k : Nat) (hk : k + 8 ≤ 48) (v : Addr) :
    Avoids kept (Write.store (a + BitVec.ofNat 64 k) v).journal := by
  have lo := area.lo
  have hi := area.hi
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := addr_sum a k (by omega)
  exact above (by omega) (by omega)

theorem stackBase {a : Addr} (area : ExitArea a) (v : Addr) :
    Avoids kept (Write.store a v).journal := by
  have lo := area.lo
  have hi := area.hi
  exact above (by omega) (by omega)

theorem roomWord {a : Addr} {n : Nat} (room : Room a n) (enough : 8 ≤ n) (v : Addr) :
    Avoids kept (Write.store (a-8) v).journal := by
  unfold Room at room
  have e : (a - 8).toNat = a.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
    simp
  exact above (by omega) (by omega)

theorem cwdWord (i : Fin 16) (v : BitVec 32) :
    Avoids kept (Write.store (fieldAddr i 724) v).journal := by
  have e := field_nat i (off := 724) (by decide)
  have := i.isLt
  refine awayKept (by omega) ?_
  rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
  · have := j.isLt
    unfold Window at hp h
    omega
  · have := j.isLt
    unfold Window at hp h
    omega
  · unfold Window at hp
    omega

theorem refsWord {c : BitVec 32} (small : c.toNat < 256) (v : BitVec 32) :
    Avoids kept (Write.store (inodeRefs c) v).journal := by
  have e := inodeRefs_toNat small
  refine awayKept (by omega) ?_
  rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
  · have := j.isLt
    unfold Window at hp h
    omega
  · have := j.isLt
    unfold Window at hp h
    omega
  · unfold Window at hp
    omega

theorem Checked.SlotModel.ProcessRun.exit_push {a ret : Addr} {x : View} (pc : x.pc = 0x200f70)
    (sp : x.regs[4] = a+40) (area : ExitArea a)
    (fetch : memLoad x.ram (a+40) 64 = ret) : Journal.Cert 6 x (ExitPushed x a ret) := by
  have s40 : a+40#64-8#64 = a+32#64 := by
    rw [show a+40#64 = a+32#64+8#64 from (BitVec.add_assoc a 32 8).symm,BitVec.add_sub_cancel]
  have s32 : a+32#64-8#64 = a+24#64 := by
    rw [show a+32#64 = a+24#64+8#64 from (BitVec.add_assoc a 24 8).symm,BitVec.add_sub_cancel]
  have s24 : a+24#64-8#64 = a+16#64 := by
    rw [show a+24#64 = a+16#64+8#64 from (BitVec.add_assoc a 16 8).symm,BitVec.add_sub_cancel]
  have s16 : a+16#64-8#64 = a+8#64 := by
    rw [show a+16#64 = a+8#64+8#64 from (BitVec.add_assoc a 8 8).symm,BitVec.add_sub_cancel]
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ ip200f70 rfl Mx.unchanged) with [sp,s40]
  · exact area.inside.sub 32 8 (by decide)
  · first
    | exact exitAreaWord area 32 (by decide) _
    | (simp only [sp,s40]; exact exitAreaWord area 32 (by decide) _)
  slot_avoid_step (Mx.mark _ _ ip200f71 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ ip200f74 rfl Mx.unchanged) with [s32]
  · exact area.inside.sub 24 8 (by decide)
  · first
    | exact exitAreaWord area 24 (by decide) _
    | (simp only [s32]; exact exitAreaWord area 24 (by decide) _)
  slot_avoid_step (Mx.mark _ _ ip200f76 rfl Mx.unchanged) with [s24]
  · exact area.inside.sub 16 8 (by decide)
  · first
    | exact exitAreaWord area 16 (by decide) _
    | (simp only [s24]; exact exitAreaWord area 16 (by decide) _)
  slot_avoid_step (Mx.mark _ _ ip200f78 rfl Mx.unchanged) with [s16]
  · exact area.inside.sub 8 8 (by decide)
  · first
    | exact exitAreaWord area 8 (by decide) _
    | (simp only [s16]; exact exitAreaWord area 8 (by decide) _)
  slot_avoid_step (Mx.mark _ _ ip200f79 rfl Mx.unchanged) with [BitVec.add_sub_cancel]
  · simpa using area.inside.sub 0 8 (by decide)
  · first
    | exact stackBase area _
    | (simp only [BitVec.add_sub_cancel]; exact stackBase area _)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,area.saved fetch⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem Checked.SlotModel.ProcessRun.exit_close_call {i : Fin 16} {x : View} {a : Addr}
    (pc : x.pc = 0x200f7a) (sp : x.regs[4] = a)
    (arg : x.regs[7] = entryAddr i) (room : Room a 80) :
    Journal.Cert 8 x (CloseEntry x i a) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ ip200f7a rfl Mx.unchanged) with [Direct.PrepCert.Form.move32X]
  slot_avoid_step (Mx.mark _ _ ip200f7d rfl Mx.unchanged) with [arg]
  slot_avoid_step (Mx.mark _ _ ip200f80 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ ip200f85 rfl Mx.unchanged) with [arg]
  slot_avoid_step (Mx.mark _ _ ip200f88 rfl Mx.unchanged)
    with [Direct.UserMap.sub64,Direct.UserMap.sub_value]
  slot_avoid_step (Mx.mark _ _ ip200f8b rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ ip200f8f rfl Mx.unchanged)
    with [Direct.UserCopy.imul32X,Direct.UserMap.imul_value]
  refine AvoidCert.call (Mx.mark _ _ ip200f96 rfl Mx.unchanged) 0x2022c0 0x200f9b
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact room.save (by decide)
  · first
    | (rw [sp]; exact roomWord room (by decide) _)
    | simpa [sp] using roomWord room (by decide) 0x200f9b
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp [arg],⟨by simp,by simp,?_⟩,by simp,by simp,by simp,
    by simp [sp],by simp [sp,word64_at]⟩
  simpa [arg] using Direct.UserMap.proc_slot32 i

registry_journal SlotModel.ProcessRun.exit_prologue

theorem Checked.SlotModel.ProcessRun.exit_inode_call {i : Fin 16} {x : View} {a : Addr}
    (pc : x.pc = 0x200f9b) (sp : x.regs[4] = a)
    (arg : x.regs[3] = entryAddr i) (room : Room a 80) (small : (cwd x.ram i).toNat < 256) :
    Journal.Cert 5 x (InodeEntry x i a) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ ip200f9b rfl Mx.unchanged) with [arg]
  · exact proc_input i (off := 724) (n := 4) (by decide)
  slot_avoid_step (Mx.mark _ _ ip200fa1 rfl Mx.unchanged)
    with [Direct.SlotModel.Form.legacyStoreImm32,Direct.Form.legacyStoreImm32,arg]
  · exact proc_write i (off := 724) (n := 4) (by decide)
  · exact cwdWord i _
  slot_avoid_step (Mx.mark _ _ ip200fab rfl Mx.unchanged)
    with [Direct.Form.mulImm32,Direct.Form.mul_value]
  all_goals try exact trivial
  slot_avoid_step (Mx.mark _ _ ip200fb2 rfl Mx.unchanged)
    with [Direct.SlotModel.FsRecovery.Close.decMem32,Direct.RandomRun.dec_value]
  · exact Direct.SlotModel.ProcessRun.cwd_area _ small
  · exact refsWord small _
  refine AvoidCert.call (Mx.mark _ _ ip200fb8 rfl Mx.unchanged) 0x2032e0 0x200fbd
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [sp]; exact room.save (by decide)
  · first
    | (rw [sp]; exact roomWord room (by decide) _)
    | simpa [sp] using roomWord room (by decide) 0x200fbd
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp [cwd,fieldAddr],?_,?_,by simp [sp,word64_at]⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · rw [sp]
    rfl

end Kernel.Proofs.Registry.PC.Journal
