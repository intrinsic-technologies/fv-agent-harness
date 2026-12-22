import Kernel.Proofs.FsRecoveryInodePut
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace FsRecovery.Inode
open Kernel.Proofs.Direct.FsRecovery.Inode
variable {x : View} {i j : Nat} {s dest bp : Addr}

theorem slot (hi : i < 256) (hj : j < 2048) : Inside Workspace (blkAddr i j) 4 := by
  have := blkAddr_bounds hi hj
  have := inodeAddr_bounds hi
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem bitmap (hj : j < 0x40000) : Inside Workspace (bitmapAddr j) 8 := by
  have := bitmapAddr_bounds hj
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem inode (hi : i < 256) : Inside Workspace (inodeAddr i) 8296 := by
  have := inodeAddr_bounds hi
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem first (hi : i < 256) : Inside Workspace (inodeAddr i) 8 := by
  have h := (inode hi).sub 0 8 (by decide)
  rw [show inodeAddr i + BitVec.ofNat 64 0 = inodeAddr i from BitVec.add_zero _] at h
  exact h

theorem Stack.saved (h : Direct.FsRecovery.Inode.Stack s) : Inside Workspace (s-8) 8 := by
  unfold Inside
  rw [h.prev]
  unfold Direct.FsRecovery.Inode.Stack at h
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl (by omega))⟩

theorem read (hi : i < 256) (hj : j < 2048) (pc : x.pc = 0x20332c)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    Cert 3 x (Read x (inoBlk x.ram i j)) := by
  apply Cert.atPc pc
  slot_step ip20332c with [Direct.Form.load32, base, idx, slot_addr]
  · exact (slot hi hj).mono fun _ => Workspace.input
  slot_step ip203333 with [Direct.PrepMap.test32, zext32_low]
  refine Cert.jcc ip203335 0x203320 0x203337 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨branch32 _ _ _ _,?_,?_,rfl⟩
  · simp [inoBlk]
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem identify (hi : i < 256) (pc : x.pc = 0x2032e8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 5 x (Identified x i) := by
  apply Cert.atPc pc
  slot_step ip2032e8 with [Direct.Form.move32]
  slot_step ip2032ea with [scale hi arg]
  slot_step ip2032f1 with [id_ea]
  slot_step ip2032f8 with [id_ea]
  · exact (first hi).mono fun _ => Workspace.input
  refine Cert.jcc ip2032fc 0x203307 0x2032fe (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨cmp_zero _ _ _,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem links (hi : i < 256) (pc : x.pc = 0x2032fe)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) :
    Cert 2 x (fun y => y.pc = (if inoNlink x.ram i = 0 then 0x203309 else 0x203307) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip2032fe with [Direct.ProcessRun.cmpDword,base,links_ea]
  · exact ((inode hi).sub 28 4 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip203305 0x203309 0x203307 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  exact ⟨cmp_zero _ _ _,rfl,rfl⟩

theorem refs (hi : i < 256) (pc : x.pc = 0x203309)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) :
    Cert 2 x (fun y => y.pc = (if inoRefs x.ram i = 0 then 0x203312 else 0x203307) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip203309 with [Direct.ProcessRun.cmpDword,base,refs_ea]
  · exact ((inode hi).sub 32 4 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip203310 0x203307 0x203312 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  exact ⟨cmp_nonzero _ _ _,rfl,rfl⟩

theorem leave (st : Direct.FsRecovery.Inode.Stack s) (low : dest.toNat < 2^30)
    (pc : x.pc = 0x203307 ∨ x.pc = 0x20337e)
    (sp : x.regs[4] = s-8) (old : memLoad x.ram (s-8) 64 = bp)
    (ret : memLoad x.ram s 64 = dest) :
    Cert 2 x (Return x s dest bp) := by
  have pair : Site x.pc (Direct.Form.pop 0x5d) ∧ Site (x.pc+1) Direct.Form.ret := by
    rcases pc with h | h
    · rw [h]; exact ⟨ip203307,ip203308⟩
    · rw [h]; exact ⟨ip20337e,ip20337f⟩
  refine Cert.issue pair.1 rfl ?_ (fun _ => ?_)
  all_goals try direct_normalize
  · rw [sp]
    exact (Stack.saved st).mono fun _ => Workspace.input
  refine Cert.retTo pair.2 dest low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp,BitVec.sub_add_cancel] using st.ret
  · simpa [View.sp,View.reg,sp,BitVec.sub_add_cancel] using ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.sub_add_cancel]
  · simp [View.put,sp]
    exact old
  · intro k hk free
    simp at free
    simp (disch := omega) [View.put]

end FsRecovery.Inode

slot_rule FsRecovery.Inode.mask
slot_rule FsRecovery.Inode.erase
slot_rule FsRecovery.Inode.advance
slot_rule FsRecovery.Inode.release
slot_rule FsRecovery.Inode.scanStep
slot_rule FsRecovery.Inode.scanLoop
slot_rule FsRecovery.Inode.header
slot_rule FsRecovery.Inode.enter
slot_rule FsRecovery.Inode.beginScan
slot_rule FsRecovery.Inode.finish
slot_rule FsRecovery.Inode.early
slot_rule FsRecovery.Inode.free
slot_rule FsRecovery.Inode.ramfs_inode_put
end Kernel.Proofs.Direct.SlotModel
