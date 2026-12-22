import Kernel.Proofs.FamilyExecCommitCleared
import Kernel.Proofs.RoleLoaderReset

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

slot_rule RoleLoader.ip2017ca
slot_rule RoleLoader.ip2017d1
slot_rule RoleLoader.ip2017d5
slot_rule RoleLoader.ip2017dc
slot_rule RoleLoader.ip2017e7
slot_rule RoleLoader.ip2017f2
slot_rule RoleLoader.ip2017fd
slot_rule RoleLoader.ip201808
slot_rule RoleLoader.ip20180d
slot_rule RoleLoader.ip201812
slot_rule RoleLoader.ip201815

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.RoleLoader (StackRegs proc proc_nat ResetCall exec_stack reset cell tf)
open Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {x : View} {i : Fin 16} {p entry sp : Addr} {width : Nat}

theorem execProcessRange (i : Fin 16) : Inside SlotModel.Workspace (proc i) 912 := by
  have := proc_nat i
  exact ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩

theorem execProcessFree (lo : (proc i).toNat + 716 ≤ p.toNat)
    (hi : p.toNat < (proc i).toNat + 760) : ¬ HighCert.physKeep p := by
  have base := proc_nat i
  intro keep
  rcases keep with (((⟨u,role⟩ | files) | pass) | filter) | mac | flag
  · unfold Window at role; omega
  · rcases files with ⟨u,h⟩ | h
    · unfold Window at h; omega
    · omega
  · rcases Registry.PC.MapJournal.extra_bounds (.inl pass) with h|h|⟨u,h⟩|h|h|h <;> omega
  · unfold Window at filter; omega
  · unfold Window at mac; omega
  · unfold Window at flag; omega

theorem execProcessAvoid (i : Fin 16) (off : Nat) (v : BitVec width)
    (safe : off + width/8 ≤ 688 ∨ 716 ≤ off ∧ off + width/8 ≤ 760) :
    Avoids (Widen Journal.kept) (Write.store (proc i + bump off) v).journal := by
  have base := proc_nat i
  have pos : (proc i + bump off).toNat = (proc i).toNat + off := addr_sum _ off (by omega)
  refine Avoids.store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · intro q hq hit
    unfold Window at hq
    rcases safe with a | b
    · exact execContextFree (i := i) (p := q) (by omega) (by omega) (.inl (.inl hit))
    · exact execProcessFree (i := i) (p := q) (by omega) (by omega) (.inl (.inl hit))

theorem execResetStores (pc : x.pc = 0x2017ca) (regs : StackRegs i 0x123fe40 x)
    (ip : x.regs[14] = entry) (read : memLoad x.ram 0x123fe60 64 = sp) :
    PhysicalJournal.Cert 11 x (ResetCall 0x123fe40 i entry sp x) := by
  have push : x.regs[4] - 8#64 = 0x123fe40 + 8#64 := by rw [regs.sp]; decide
  have arg : x.regs[5] + 0xffffffffffffffd0#64 = 0x123fe40 + 32#64 := by rw [regs.bp]; decide
  have get : memLoad x.ram (0x123fe40 + 32#64) 64 = sp := read
  have area := execProcessRange i
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017ca rfl unchanged rfl) with [regs.bx,ip]
  · exact area.sub 648 8 (by decide)
  · exact execProcessAvoid i 648 _ (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017d1 rfl unchanged rfl) with []
  · rw [arg]; direct_bounds
  rw [arg,exec_stack.scratch.read,get]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017d5 rfl unchanged rfl) with [regs.bx]
  · exact area.sub 672 8 (by decide)
  · exact execProcessAvoid i 672 _ (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017dc rfl unchanged rfl) with [regs.bx]
  · exact area.sub 656 8 (by decide)
  · exact execProcessAvoid i 656 _ (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017e7 rfl unchanged rfl) with [regs.bx]
  · exact area.sub 680 8 (by decide)
  · exact execProcessAvoid i 680 _ (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017f2 rfl unchanged rfl) with [regs.bx]
  · exact area.sub 664 8 (by decide)
  · exact execProcessAvoid i 664 _ (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017fd rfl unchanged rfl) with [regs.bx]
  · exact area.sub 736 8 (by decide)
  · exact execProcessAvoid i 736 _ (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201808 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20180d rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201812 rfl unchanged rfl) with [regs.bx]
  refine AvoidCert.call (markOther _ _ SlotModel.RoleLoader.ip201815 rfl unchanged rfl)
    0x206e60 0x20181a (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · rw [push]; slot_guard []
  · rw [push]
    exact PhysicalJournal.above (by decide) (by decide)
  rw [push]
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp [bump],?_,?_⟩
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
  · simp [reset,cell,tf,BitVec.add_assoc]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
