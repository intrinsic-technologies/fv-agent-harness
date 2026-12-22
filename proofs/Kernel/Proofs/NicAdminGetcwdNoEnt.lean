import Kernel.Proofs.NicAdminDirDenied
import Kernel.Proofs.FsRecoveryInodeEntry
import Kernel.Proofs.FsRecoveryInodeHeader
import Kernel.Proofs.FsRecoverySlotInode

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip204e8d : Site 0x204e8d (Form.load32 1 (.base 7 (.d32 0x2d4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip204e93 : Site 0x204e93 (Form.mulImm32 0x48 0xc1 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204e9a : Site 0x204e9a (cmpDword (.base 0 (.d32 0x222afc)) 0) :=
  ⟨cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,cmpDword_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip204ea1 : Site 0x204ea1 (Form.jcc32 4 0xf7) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204f9e : Site 0x204f9e (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204fa5 : Site 0x204fa5 (Form.ret) :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip204e8d
slot_rule ProcessRun.ip204e93
slot_rule ProcessRun.ip204e9a
slot_rule ProcessRun.ip204ea1
slot_rule ProcessRun.ip204f9e
slot_rule ProcessRun.ip204fa5
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh popped popped_keep popped_bp Rejected)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {dst : Addr} {x y z v : View}

structure Returned (rs : Direct.ProcessRun.Regs) (m : Ram) (result : Addr) (v : View) : Prop where
  pc : v.pc = 0x200cae
  sp : v.regs[4] = 0x123ff20
  value : v.regs[0] = result
  keep : KeepsRegs [0,1,4] rs v.regs
  memory : v.ram = m

theorem flags_open (fl : Addr) (c : BitVec 32) (ne : c ≠ 0) :
    condHolds 4 (StatusFlags.ofRFLAGS ((cmpSpec c 0).store fl)) = false := by
  rw [StatusFlags.ofRFLAGS_store]
  exact (cap_zero c).trans (by simpa using ne)

theorem cwd_base (c : BitVec 32) :
    BitVec.setWidth 64 c * 8296#64 = BitVec.ofNat 64 (8296 * c.toNat) := by
  have := c.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem getcwdNoEnt (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0)
    (small : (memLoad m (fieldAddr i 724) 32).toNat < 256)
    (dead : memLoad m (KernelObjects.Ramfs.inodeAddr (memLoad m (fieldAddr i 724) 32).toNat + 28#64) 32 = 0) :
    SysTransition.History.Safe.Proof 8 ⟨0x204e80,rs,fl,m⟩
      (Returned rs m 0xfffffffffffffffe) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip204e80 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact proc_input i (off := 708) (n := 4) (by decide)
  · change SysTransition.History.Safe.Proof 7
      ⟨0x204e87,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204e87 rfl sameMx)
      0x204f96 0x204e8d (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x204e8d) ?ip ?go
    case ip =>
      show (if condHolds 4 (StatusFlags.ofRFLAGS
          ((cmpSpec (memLoad m (fieldAddr i 708) 32) 0).store fl))
        then (0x204f96 : Addr) else 0x204e8d) = 0x204e8d
      rw [flags_open fl _ cap]
      rfl
    case go =>
      try dsimp only
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e8d rfl sameMx) with [proc]
      · exact proc_input i (off := 724) (n := 4) (by decide)
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e93 rfl sameMx) with
        [proc,Direct.Form.mulImm32,Direct.Form.mul_value]
      have fa : entryAddr i + 724#64 = fieldAddr i 724 := rfl
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e9a rfl sameMx) with
        [Direct.ProcessRun.cmpDword,fa,cwd_base,FsRecovery.Inode.links_ea]
      · exact ((FsRecovery.Inode.inode small).sub 28 4 (by decide)).mono fun _ => Workspace.input
      refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204ea1 rfl sameMx)
        0x204f9e 0x204ea7 (by decide +kernel) rfl (by decide) rfl ?_
      refine AvoidCert.atPc (pc := 0x204f9e) ?ip2 ?go2
      case ip2 =>
        simp only [StatusFlags.ofRFLAGS_store,dead]
        decide +kernel
      case go2 =>
        try dsimp only
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204f9e rfl sameMx) with [sp]
        refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip204fa5 rfl sameMx)
          0x200cae (by decide) rfl ?_ ?_ ?_
        all_goals try direct_normalize
        · slot_guard [sp]
        · simpa [sp] using ret
        apply AvoidCert.done
        refine ⟨rfl,by simp [sp],by simp,?_,rfl⟩
        intro t ht keep
        simp at keep
        simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
