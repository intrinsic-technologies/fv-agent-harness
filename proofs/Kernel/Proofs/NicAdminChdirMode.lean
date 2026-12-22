import Kernel.Proofs.NicAdminChdirTests
import Kernel.Proofs.FamilyExecPrePerm

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (cmp_eq4 ne_none jne4 dil_byte test_z)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem chdirNotDir {rs : Direct.ProcessRun.Regs} {y : View} (h : ChdirBack rs y)
    (zero : y.regs[0] = 0) {n : Nat} (hn : n < 256)
    (hino : memLoad y.ram (0x123ff04#64) 32 = BitVec.ofNat 32 n)
    (nd : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr n + 16#64) 32) ≠ 0x4000) :
    SysTransition.History.Safe.Proof (12+4) y
      (fun z => ∃ u, ChdirReturned rs u z ∧ u.regs[0] = 0xffffffffffffffec ∧ u.ram = y.ram) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d4a rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204d4d rfl sameMx) 0x204d5e
    0x204d4f (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,zero] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d5e rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d61 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d66 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204d69 rfl sameMx) 0x204e3b
    0x204d6f (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,cmp_eq4,hino,ne_none n hn] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d6f rfl sameMx) with
    [sp,bp,BitVec.reduceAdd,hino,Direct.Form.mulImm32,Direct.Form.mul_value,
      FsRun.Open.Mode.scale hn]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d76 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d7b rfl sameMx) with
    [sp,EntryRestore.Nic.Wait.mask,FsRun.Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d81 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d88 rfl sameMx) with
    [sp,Direct.PrepMap.cmpImm32]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204d8e rfl sameMx) 0x204d4f
    0x204d90 (by decide +kernel) rfl (by decide) rfl ?_
  split
  rotate_left
  next hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne4,Direct.UserAlloc.and_value] at hz
    exact nd hz
  refine (chdirUnwindAt (y := y) h ?_).weaken fun z ⟨u,hz,hr,hm⟩ => ⟨u,hz,by rw [hr]; simp,hm⟩
  simp [sp]

structure AtChdirPerm (R : Ram) (n : Nat) (u : BitVec 32) (P : Addr) (z : View) : Prop where
  pc : z.pc = 0x204db5
  sp : z.regs[4] = 0x123ff00
  ax : z.regs[0] = 0xfffffffffffffff3
  cx : z.regs[1] = (BitVec.ofNat 32 n).setWidth 64
  dx : z.regs[2] = BitVec.ofNat 64 (8296 * n)
  bx : z.regs[3] = P
  ram : z.ram = R
  jump : condHolds 4#4 (StatusFlags.ofRFLAGS z.flags) = !decide (FsRun.Resolve.curSearch R n u)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
