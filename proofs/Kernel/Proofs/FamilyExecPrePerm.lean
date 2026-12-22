import Kernel.Proofs.FamilyExecPreResolveCheck
import Kernel.Proofs.FamilyPathsResolveSearch

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem dil_byte (x : View) : (Direct.Form.ImmMode.rex 0x40).byte 0xc7 x = x.regs[7].setWidth 8 :=
  rfl

structure AtPermTest (rs : Direct.ProcessRun.Regs) (R : Ram) (n : Nat) (u : BitVec 32)
    (z : View) : Prop where
  pc : z.pc = 0x205094
  sp : z.regs[4] = 0x123fe70
  ax : z.regs[0] = 0xfffffffffffffff3
  cx : z.regs[1] = (BitVec.ofNat 32 n).setWidth 64
  bx : z.regs[3] = 0x123fedc
  argv : z.regs[12] = rs[2]
  envp : z.regs[13] = rs[1]
  r15 : z.regs[15] = rs[15]
  ram : z.ram = R
  jump : condHolds 4#4 (StatusFlags.ofRFLAGS z.flags) = !decide (FsRun.Resolve.curSearch R n u)

theorem toPermTest {rs : Direct.ProcessRun.Regs} {y : View} {i : Fin 16}
    (h : ResolveReturned rs y) (zero : y.regs[0] = 0) (proc : rs[7] = entryAddr i)
    {n : Nat} (hn : n < 256) (hino : memLoad y.ram (0x123fe7c#64) 32 = BitVec.ofNat 32 n)
    (reg : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr n + 16#64) 32) = 0x8000) :
    SysTransition.History.Safe.Proof 19 y
      (AtPermTest rs y.ram n (memLoad y.ram (entryAddr i + 0x2bc) 32)) := by
  have sp := h.sp
  have bp := h.bp
  have r14 : y.regs[14] = entryAddr i := h.caller.trans proc
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205039 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20503c rfl sameMx) 0x205047
    0x20503e (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',zero] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205047 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20504a rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20504f rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205052 rfl sameMx) 0x20509c
    0x205054 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,cmp_eq4,bp,hino,ne_none n hn] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205054 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd,hino,Direct.Form.mulImm32,Direct.Form.mul_value,
      FsRun.Open.Mode.scale hn]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20505b rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205060 rfl sameMx) with
    [sp,EntryRestore.Nic.Wait.mask,FsRun.Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205066 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20506dc rfl sameMx) with
    [sp,Direct.PrepMap.cmpImm32]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205073 rfl sameMx) 0x20503e
    0x205075 (by decide +kernel) rfl (by decide) rfl ?_
  split
  next hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne4,Direct.UserAlloc.and_value] at hz
    exact hz reg
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205075 rfl sameMx) with
    [sp,FsRun.Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hn).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20507b rfl sameMx) with
    [sp,FsRun.Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205081 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205083 rfl sameMx) with
    [sp,Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,
      Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  slot_avoid_step (stamp _ _ SlotModel.DwordCompare.ip205086 rfl sameMx) with
    [sp,r14,Direct.DwordCompare.regMemX,Direct.DwordCompare.loadFlags]
  · exact ProcessRun.proc_input i (off := 0x2bc) (n := 4) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20508d rfl sameMx) with
    [sp,Direct.PrepMap.cmov32,Direct.Form.assign]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205090 rfl sameMx) with
    [sp,Direct.Form.testF6,dil_byte]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · simp
  · simp [h.out]
  · simp [h.argv]
  · simp [h.envp]
  · simp [h.r15]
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

theorem resolveNoExec {rs : Direct.ProcessRun.Regs} {y z : View} {n : Nat} {u : BitVec 32}
    (h0 : ResolveReturned rs y) (h : AtPermTest rs y.ram n u z)
    (no : ¬ FsRun.Resolve.curSearch y.ram n u) :
    SysTransition.History.Safe.Proof 6 z (ResolveFailed rs y.ram 0xfffffffffffffff3) := by
  have sp := h.sp
  apply AvoidCert.bind (n := 1) (k := 5) (Q := fun w => AtEpilogue rs w ∧
    w.regs[0] = 0xfffffffffffffff3 ∧ w.ram = y.ram)
  · apply AvoidCert.atPc h.pc
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205094 rfl sameMx) 0x20503e
      0x205096 (by decide +kernel) rfl (by decide) rfl ?_
    have jump := h.jump
    simp only [no,decide_false,Bool.not_false] at jump
    split
    case isFalse hz => exact absurd jump hz
    apply AvoidCert.done
    refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals (try simp [sp,h.argv,h.envp,h.r15,h.ax,h.ram])
    all_goals (try rw [h.ram])
    all_goals first | exact h0.bxWord | exact h0.r14Word | exact h0.bpWord | exact h0.retWord
  · rintro w ⟨ep,ax,ram⟩
    have e := resolveEpilogue ep
    rw [ax,ram] at e
    exact e

theorem resolveOk {rs : Direct.ProcessRun.Regs} {y z : View} {n : Nat} {u : BitVec 32}
    (h0 : ResolveReturned rs y) (h : AtPermTest rs y.ram n u z)
    (yes : FsRun.Resolve.curSearch y.ram n u) :
    SysTransition.History.Safe.Proof 9 z
      (ResolveFailed rs (memStore y.ram 0x123fedc (BitVec.ofNat 32 n)) 0) := by
  have sp := h.sp
  have bx := h.bx
  have cx := h.cx
  have w1 : memLoad (memStore y.ram 0x123fedc (BitVec.ofNat 32 n)) 0x123fe80 64 = rs[7] := by
    direct_readback [h0.bxWord]
    exact h0.bxWord
  have w2 : memLoad (memStore y.ram 0x123fedc (BitVec.ofNat 32 n)) 0x123fe88 64 = rs[14] := by
    direct_readback [h0.r14Word]
    exact h0.r14Word
  have w3 : memLoad (memStore y.ram 0x123fedc (BitVec.ofNat 32 n)) 0x123fe90 64 = 0x123ff10 := by
    direct_readback [h0.bpWord]
    exact h0.bpWord
  have w4 : memLoad (memStore y.ram 0x123fedc (BitVec.ofNat 32 n)) 0x123fe98 64 = 0x2019b0 := by
    direct_readback [h0.retWord]
    exact h0.retWord
  apply AvoidCert.bind (n := 4) (k := 5) (Q := fun w => AtEpilogue rs w ∧
    w.regs[0] = 0 ∧ w.ram = memStore y.ram 0x123fedc (BitVec.ofNat 32 n))
  · apply AvoidCert.atPc h.pc
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205094 rfl sameMx) 0x20503e
      0x205096 (by decide +kernel) rfl (by decide) rfl ?_
    have jump := h.jump
    simp only [yes,decide_true,Bool.not_true] at jump
    split
    case isTrue hz => exact absurd (jump.symm.trans hz) Bool.false_ne_true
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205096 rfl sameMx) with [sp,bx,cx]
    · slot_guard [sp,bx]
    · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205098 rfl sameMx) with [sp]
    refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20509a rfl sameMx) 0x20503e
      (by decide +kernel) (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals (try simp [sp,h.argv,h.envp,h.r15,h.ram,bx,cx])
    all_goals first | exact w1 | exact w2 | exact w3 | exact w4
  · rintro w ⟨ep,ax,ram⟩
    have e := resolveEpilogue ep
    rw [ax,ram] at e
    exact e

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
