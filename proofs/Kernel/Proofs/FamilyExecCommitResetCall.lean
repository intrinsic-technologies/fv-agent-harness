import Kernel.Proofs.FamilyExecCommitVectors
import Kernel.Proofs.RoleLoaderTfClear
import Kernel.Proofs.NicAdminMacFillRxCheck

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

slot_rule RoleLoader.ip2017b4
slot_rule RoleLoader.ip2017b7
slot_rule RoleLoader.ip2017be
slot_rule RoleLoader.ip2017c3
slot_rule RoleLoader.ip2017c5
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Direct.LoaderBoundary (AvoidCert)
open Direct.RoleLoader (StackRegs proc proc_nat tf tf_nat)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {x y : View} {i : Fin 16} {w : InitialWorld} {entry p : Addr}

structure ExecResetCall (i : Fin 16) (entry : Addr) (y : View) : Prop where
  pc : y.pc = 0x206ef0
  sp : y.regs[4] = 0x123fe48
  bp : y.regs[5] = 0x123fe90
  bx : y.regs[3] = proc i
  userPc : y.regs[14] = entry
  info : y.regs[15] = 0x123fea8
  dst : y.regs[7] = tf i
  byte : y.regs[6] = 0
  len : y.regs[2] = bump 176
  fetch : memLoad y.ram 0x123fe48 64 = 0x2017ca

theorem execResetCall (pc : x.pc = 0x2017b4) (regs : StackRegs i 0x123fe40 x)
    (info : x.regs[15] = 0x123fea8) :
    PhysicalJournal.Cert 5 x (fun y => ExecResetCall i (memLoad x.ram 0x123fea8 64) y ∧
      y.ram = memStore x.ram 0x123fe48 0x2017ca#64) := by
  have sp : x.regs[4] = 0x123fe50 := regs.sp
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017b4 rfl unchanged rfl) with [info]
  · slot_guard [info]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017b7 rfl unchanged rfl) with [regs.bx]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017be rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017c3 rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ SlotModel.RoleLoader.ip2017c5 rfl unchanged rfl)
    0x206ef0 0x2017ca (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact PhysicalJournal.above (by decide) (by decide)
  apply AvoidCert.done
  exact ⟨⟨rfl,by simp [sp],by simpa using regs.bp,by simpa using regs.bx,by simp,
    by simpa using info,by simp [tf],by simp,by simp [bump],by simp [sp,word64_at]⟩,
    by simp [sp]⟩

theorem ExecResetCall.actual (h : ExecResetCall i entry x) (mt : Matches x y) :
    ExecResetCall i entry y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.bx],
    by rw [mt.regs,h.userPc],by rw [mt.regs,h.info],by rw [mt.regs,h.dst],
    by rw [mt.regs,h.byte],by rw [mt.regs,h.len],(mt.mem.load (by direct_bounds)).trans h.fetch⟩

theorem ExecResetCall.caller (h : ExecResetCall i entry x) :
    SlotModel.Fill.Caller 0x123fe40 0x2017ca (tf i) 176 x := by
  have base := proc_nat i
  have pos := tf_nat i
  refine ⟨h.pc,h.sp,h.dst,h.len,fun _ => ?_,?_,fun _ => ?_,by decide,h.fetch⟩
  · exact ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩
  · refine ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨?_,?_⟩)⟩
    all_goals simp only [BitVec.reduceToNat] at lo hi; omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega

theorem execContextFree (lo : (proc i).toNat ≤ p.toNat)
    (hi : p.toNat < (proc i).toNat + 688) : ¬ HighCert.physKeep p := by
  have base := proc_nat i
  intro keep
  rcases keep with (((⟨u,role⟩ | files) | pass) | filter) | mac | flag
  · unfold Window at role
    omega
  · rcases files with ⟨u,h⟩ | h
    · unfold Window at h; omega
    · omega
  · rcases Registry.PC.MapJournal.extra_bounds (.inl pass) with h|h|⟨u,h⟩|h|h|h <;> omega
  · unfold Window at filter; omega
  · unfold Window at mac; omega
  · unfold Window at flag; omega

theorem ExecResetCall.track (h : ExecResetCall i entry x) :
    HighCert.ATrackX w (i ≠ 0) HighCert.physKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (Direct.Fill.cost 176) x
      (Direct.Fill.Post 0x123fe40 0x2017ca (tf i) 176 x) := by
  have base := proc_nat i
  have pos := tf_nat i
  have save : ∀ j, j < 8 → ¬ HighCert.physKeep (x.regs[4] - 8#64 + BitVec.ofNat 64 j) := by
    intro j hj hit
    rw [h.sp] at hit
    change HighCert.physKeep (0x123fe40 + BitVec.ofNat 64 j) at hit
    have low := HighCert.physKeep_low hit
    rw [addr_sum _ _ (by simp; omega)] at low
    simp only [BitVec.reduceToNat] at low
    omega
  have dest : ∀ j, j < 176 → ¬ HighCert.physKeep (tf i + bump j) := by
    intro j hj
    have ea : (tf i + bump j).toNat = (tf i).toNat + j := addr_sum _ j (by omega)
    exact execContextFree (i := i) (by omega) (by omega)
  exact (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
    (w := w) (C := i ≠ 0) (D := fun _ => False) (J := UserCopy.Bulk.slotStores true i)
    h.caller (by decide) (by decide) (fun _ => by omega) (fun _ => by omega) save dest).weaken
    fun _ post => post.1

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
