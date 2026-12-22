import Kernel.Proofs.FamilyExecCommitMapped
import Kernel.Proofs.FamilyExecPreArgvStr
import Kernel.Proofs.RoleLoaderStringSites
import Kernel.Proofs.RoleLoaderStackAccess
import Kernel.Proofs.UserCopyRunPreflight

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule RoleLoader.ip201768
slot_rule RoleLoader.ip20176f
slot_rule RoleLoader.ip201779
slot_rule RoleLoader.ip20177c
slot_rule RoleLoader.ip201783
slot_rule RoleLoader.ip201787
slot_rule RoleLoader.ip20178c
slot_rule RoleLoader.ip20178f
slot_rule RoleLoader.ip201792
slot_rule RoleLoader.ip201797
slot_rule RoleLoader.ip20179a
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Direct.RoleLoader (StackRegs StackPages ArgBuffer)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {x y : View} {i : Fin 16} {m : Ram} {va src len ret : Addr}

def execStringAddr (len : Addr) : Addr :=
  (0x103ef0000#64 - len + 0x100000) &&& 0xfffffffffffffff0

theorem execAlignNat (a : Addr) :
    (a &&& 0xfffffffffffffff0).toNat = a.toNat / 16 * 16 := by
  rw [BitVec.toNat_and]
  have := a.isLt
  change a.toNat &&& (2^64 - 2^4) = a.toNat / 16 * 16
  rw [X86Proofs.Refine.Masks.and_two_pow_sub_two_pow _ 64 4 (by decide)]
  omega

theorem execStringAddr.bounds (small : len.toNat ≤ 4096) :
    0x103fef000 ≤ (execStringAddr len).toNat ∧
      (execStringAddr len).toNat + len.toNat ≤ 0x103ff0000 := by
  have raw : 0x103ef0000#64 - len + 0x100000 = 0x103ff0000#64 - len := by bv_kernel
  have fit : len ≤ 0x103ff0000#64 := by rw [BitVec.le_def]; simp; omega
  unfold execStringAddr
  rw [raw,execAlignNat,BitVec.toNat_sub_of_le fit]
  simp only [BitVec.reduceToNat]
  omega

theorem execStringAccess (pages : StackPages i 256 m) (small : len.toNat ≤ 4096) :
    Direct.UserCopy.Access.result m true i (execStringAddr len) len = 0 := by
  by_cases empty : len = 0
  · simp [Direct.UserCopy.Access.result,empty]
  obtain ⟨lo,hi⟩ := execStringAddr.bounds small
  have pos : 0 < len.toNat := Nat.pos_of_ne_zero fun h => empty (BitVec.eq_of_toNat_eq h)
  exact pages.access ⟨by omega,pos,hi⟩

theorem execStringBuffer (small : len.toNat ≤ 4096) : ArgBuffer 0x210b20 len := by
  unfold ArgBuffer
  simp only [BitVec.reduceToNat]
  omega

theorem execStringSize (args : ExecPre.ExecArgs m) : (memLoad m 0x210b18 64).toNat ≤ 4096 := by
  obtain ⟨argv,envp,v⟩ := args
  rw [v.len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := v.fits; omega)]
  exact v.fits

structure ExecStackCopy (i : Fin 16) (va src len ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x205b90
  sp : x.regs[4] = 0x123fe48
  bp : x.regs[5] = 0x123fe90
  bx : x.regs[3] = Direct.RoleLoader.proc i
  dst : x.regs[6] = va
  source : x.regs[2] = src
  size : x.regs[1] = len
  arg : x.regs[7] = Direct.RoleLoader.proc i
  fetch : memLoad x.ram 0x123fe48 64 = ret

theorem ExecStackCopy.request (h : ExecStackCopy i va src len ret x)
    (low : ret.toNat < 2^30) (data : Direct.UserMap.LayoutWords x.ram) :
    Direct.UserCopy.Bulk.Request x.ram true i va len 0x123fe00 ret x :=
  ⟨⟨h.pc,h.sp,by direct_bounds,h.fetch,low⟩,h.arg,h.dst,h.size,data,.refl _,by decide,by decide⟩

theorem ExecStackCopy.actual (h : ExecStackCopy i va src len ret x) (mt : Matches x y) :
    ExecStackCopy i va src len ret y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.bp],by rw [mt.regs,h.bx],
    by rw [mt.regs,h.dst],by rw [mt.regs,h.source],by rw [mt.regs,h.size],by rw [mt.regs,h.arg],
    (mt.mem.load (by direct_bounds)).trans h.fetch⟩

theorem execStringCall (pc : x.pc = 0x201768) (regs : StackRegs i 0x123fe40 x)
    (size : memLoad x.ram 0x210b18 64 = len) :
    PhysicalJournal.Cert 9 x (fun y =>
      ExecStackCopy i (execStringAddr len) 0x210b20 len 0x201797 y ∧
      y.regs[14] = execStringAddr len ∧ y.ram = memStore x.ram 0x123fe48 0x201797#64) := by
  have sp : x.regs[4] = 0x123fe50 := regs.sp
  refine AvoidCert.issue (markOther _ _ SlotModel.RoleLoader.ip201768 rfl unchanged rfl)
    pc ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Direct.Inputs (x.pc+7+(0xf3a9#32).signExtend 64) 8
    rw [pc]
    direct_bounds
  change PhysicalJournal.Cert 8
    ⟨x.pc+7,x.put 1 (memLoad x.ram (x.pc+7+(0xf3a9#32).signExtend 64) 64),x.flags,x.ram⟩ _
  rw [pc]
  change PhysicalJournal.Cert 8
    ⟨0x20176f,x.put 1 (memLoad x.ram 0x210b18 64),x.flags,x.ram⟩ _
  rw [size]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20176f rfl unchanged rfl) with [Direct.Form.imm64]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201779 rfl unchanged rfl)
    with [Direct.Form.sub64,Direct.UserMap.sub64,Direct.UserMap.sub_value]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20177c rfl unchanged rfl)
    with [Direct.Form.addImm32,Direct.Form.add_value]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201783 rfl unchanged rfl)
    with [Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,
      Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm,Direct.Form.ImmMode.reg,Direct.Form.ImmMode.byte,
      byteRegGpr,Direct.Form.sub_value,Direct.Form.mul_value,Direct.UserMap.and_value,
      Direct.Form.immXor_value]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201787 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20178c rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20178f rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ SlotModel.RoleLoader.ip201792 rfl unchanged rfl)
    0x205b90 0x201797 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact PhysicalJournal.above (by decide) (by decide)
  apply AvoidCert.done
  exact ⟨⟨rfl,by simp [sp],by simpa using regs.bp,by simpa using regs.bx,by simp [execStringAddr],
    by simp,by simp,by simpa using regs.bx,by simp [sp,word64_at]⟩,
    by simp [execStringAddr],by simp [sp]⟩

theorem execStringBack (pc : x.pc = 0x201797) (ok : x.regs[0] = 0) :
    PhysicalJournal.Cert 2 x (fun y => y.pc = 0x201881 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201797 rfl unchanged rfl)
    with [Direct.Form.test64,ok]
  refine AvoidCert.jcc32 (markOther _ _ SlotModel.RoleLoader.ip20179a rfl unchanged rfl)
    0x201881 0x2017a0 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  exact .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
