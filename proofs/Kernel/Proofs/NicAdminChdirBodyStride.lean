import Kernel.Proofs.NicAdminChdirGrant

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

theorem chdirNoEntS {rs : Direct.ProcessRun.Regs} {y : View} (h : ChdirBack rs y)
    (zero : y.regs[0] = 0) (absent : memLoad y.ram 0x123ff04 32 = 0xffffffff) :
    SysTransition.History.Safe.Proof (2+(4+(2+4))) y
      (fun z => ∃ u, ChdirReturned rs u z ∧ u.regs[0] = 0xfffffffffffffffe ∧ u.ram = y.ram ∧
        u.regs[15] = y.regs[15]) := by
  have bp := h.bp
  have ea : y.regs[5] + 18446744073709551604#64 = 0x123ff04 := by rw [bp]; rfl
  have absent' : memLoad y.ram (19136260#64) 32 = 4294967295 := absent
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d4a rfl sameMx) with []
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204d4d rfl sameMx)
    0x204d5e 0x204d4f (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204d5e) ?ip ?go
  case ip =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [rootTestZ']
    simp [zero]
    rfl
  case go =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d5e rfl sameMx) with [bp,ea,absent]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d61 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d66 rfl sameMx) with []
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204d69 rfl sameMx)
    0x204e3b 0x204d6f (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204e3b) ?ip2 ?go2
  case ip2 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [cmpEq]
    simp
    rw [absent']
    rfl
  case go2 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e3b rfl sameMx) with []
  all_goals try direct_normalize
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ip204e42 rfl sameMx) 0x204d4f
    (by decide +kernel) (by decide) rfl ?_
  refine (chdirUnwindAt (y := y) h ?_).weaken fun z ⟨u,hz,hr,hm⟩ =>
    ⟨u,hz,by rw [hr]; simp,hm,by rw [hr]; simp⟩
  simp [h.sp]

theorem chdirNotDirS {rs : Direct.ProcessRun.Regs} {y : View} (h : ChdirBack rs y)
    (zero : y.regs[0] = 0) {n : Nat} (hn : n < 256)
    (hino : memLoad y.ram (0x123ff04#64) 32 = BitVec.ofNat 32 n)
    (nd : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr n + 16#64) 32) ≠ 0x4000) :
    SysTransition.History.Safe.Proof (12+4) y
      (fun z => ∃ u, ChdirReturned rs u z ∧ u.regs[0] = 0xffffffffffffffec ∧ u.ram = y.ram ∧
        u.regs[15] = y.regs[15]) := by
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
  refine (chdirUnwindAt (y := y) h ?_).weaken fun z ⟨u,hz,hr,hm⟩ =>
    ⟨u,hz,by rw [hr]; simp,hm,by rw [hr]; simp⟩
  simp [sp]

theorem chdirToPermS {rs : Direct.ProcessRun.Regs} {y : View} {i : Fin 16} (h : ChdirBack rs y)
    (bxr : y.regs[3] = entryAddr i) (zero : y.regs[0] = 0) {n : Nat} (hn : n < 256)
    (hino : memLoad y.ram (0x123ff04#64) 32 = BitVec.ofNat 32 n)
    (dir : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr n + 16#64) 32) = 0x4000) :
    SysTransition.History.Safe.Proof 20 y (fun z =>
      AtChdirPerm y.ram n (memLoad y.ram (entryAddr i + 0x2bc) 32) (entryAddr i) z ∧
        z.regs[15] = y.regs[15]) := by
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
  next hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne4,Direct.UserAlloc.and_value] at hz
    exact hz dir
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d90 rfl sameMx) with
    [sp,FsRun.Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hn).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d96 rfl sameMx) with
    [sp,FsRun.Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d9c rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204d9e rfl sameMx) with
    [sp,Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,
      Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  slot_avoid_step (stamp _ _ SlotModel.DwordCompare.ip204da1 rfl sameMx) with
    [sp,bxr,Direct.DwordCompare.regMem,Direct.DwordCompare.loadFlags]
  · exact ProcessRun.proc_input i (off := 0x2bc) (n := 4) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204da7 rfl sameMx) with
    [sp,Direct.PrepMap.cmov32,Direct.Form.assign]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204daa rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204db1 rfl sameMx) with
    [sp,Direct.Form.testF6,dil_byte]
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [sp]
  · simp
  · simp
  · simp
  · simp [bxr]
  · simp
  · simp only [StatusFlags.ofRFLAGS_store]
    unfold FsRun.Resolve.curSearch FsRun.Resolve.searchBits
    by_cases same : inoUid y.ram n = memLoad y.ram (entryAddr i + 0x2bc) 32
    · simp_all [inoUid,inoMode]
      rw [FsRun.Resolve.search_cond]
      simp
      first | rfl | simp [beq_iff_eq]
    · simp_all [inoUid,inoMode]
      rw [FsRun.Resolve.search_cond]
      simp_all
      first | rfl | simp [beq_iff_eq]
  · simp

theorem chdirNoSearchS {rs : Direct.ProcessRun.Regs} {y z : View} {n : Nat} {u : BitVec 32}
    {P : Addr} (h0 : ChdirBack rs y) (h : AtChdirPerm y.ram n u P z)
    (no : ¬ FsRun.Resolve.curSearch y.ram n u) :
    SysTransition.History.Safe.Proof (1+4) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0xfffffffffffffff3 ∧ v.ram = y.ram ∧
        v.regs[15] = z.regs[15]) := by
  obtain ⟨zp,zr,zf,zm⟩ := z
  obtain ⟨pc,sp,ax,_,_,_,ram,jump⟩ := h
  dsimp only at pc sp ax ram jump
  subst ram
  simp only [no,decide_false,Bool.not_false] at jump
  apply AvoidCert.atPc pc
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204db5 rfl sameMx) 0x204d4f
    0x204db7 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz => exact absurd jump hz
  exact (chdirUnwindAt (y := y) h0 sp).weaken fun w ⟨v,hw,hr,hm⟩ =>
    ⟨v,hw,by rw [hr]; exact ax,hm,by simp [hr]⟩

theorem chdirFinishS {rs : Direct.ProcessRun.Regs} {x : View} (pc : x.pc = 0x204e6a)
    (sp : x.regs[4] = 0x123ff00) (fr : ChdirFrame rs x.ram) :
    SysTransition.History.Safe.Proof (2+4) x
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧ v.ram = x.ram ∧
        v.regs[15] = x.regs[15]) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e6a rfl sameMx) with
    [Direct.Form.xor_self]
  all_goals try direct_normalize
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ip204e6c rfl sameMx) 0x204d4f
    (by decide +kernel) (by decide) rfl ?_
  refine (chdirUnwindAtRam ?_ fr.bx fr.rbp fr.ret).weaken fun w ⟨v,hw,hr,hm⟩ =>
    ⟨v,hw,by rw [hr]; simp,hm,by rw [hr]; simp⟩
  simp [sp]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
