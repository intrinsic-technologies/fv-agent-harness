import Kernel.Proofs.FamilyExecPreResolveTail
import Kernel.Proofs.FsRecoveryInodeHeader
import Kernel.Proofs.FamilyPathsResolveDotBranch
import Kernel.Proofs.WordCompareOpenMode
import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.WordCompareOpenTailSites

namespace Kernel.Proofs.Direct.ProcessRun.ExecPre
open X86Proofs
set_option autoImplicit false

theorem ip20506dc : Site 0x20506d (Direct.PrepMap.cmpImm32 0xfe 0x8000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun.ExecPre

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip205047
slot_rule ProcessRun.ExecPre.ip20504a
slot_rule ProcessRun.ExecPre.ip20504f
slot_rule ProcessRun.ExecPre.ip205052
slot_rule ProcessRun.ExecPre.ip205054
slot_rule ProcessRun.ExecPre.ip20505b
slot_rule ProcessRun.ExecPre.ip205060
slot_rule ProcessRun.ExecPre.ip205066
slot_rule ProcessRun.ExecPre.ip20506dc
slot_rule ProcessRun.ExecPre.ip205073
slot_rule ProcessRun.ExecPre.ip205075
slot_rule ProcessRun.ExecPre.ip20507b
slot_rule ProcessRun.ExecPre.ip205081
slot_rule ProcessRun.ExecPre.ip205083
slot_rule ProcessRun.ExecPre.ip20508d
slot_rule ProcessRun.ExecPre.ip205090
slot_rule ProcessRun.ExecPre.ip205094
slot_rule ProcessRun.ExecPre.ip205096
slot_rule ProcessRun.ExecPre.ip205098
slot_rule ProcessRun.ExecPre.ip20509a
slot_rule ProcessRun.ExecPre.ip20509c
slot_rule ProcessRun.ExecPre.ip2050a3

end Kernel.Proofs.Direct.SlotModel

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

structure AtEpilogue (rs : Direct.ProcessRun.Regs) (y : View) : Prop where
  pc : y.pc = 0x20503e
  sp : y.regs[4] = 0x123fe70
  argv : y.regs[12] = rs[2]
  envp : y.regs[13] = rs[1]
  r15 : y.regs[15] = rs[15]
  bxWord : memLoad y.ram 0x123fe80 64 = rs[7]
  r14Word : memLoad y.ram 0x123fe88 64 = rs[14]
  bpWord : memLoad y.ram 0x123fe90 64 = 0x123ff10
  retWord : memLoad y.ram 0x123fe98 64 = 0x2019b0

theorem resolveEpilogue {rs : Direct.ProcessRun.Regs} {y : View} (h : AtEpilogue rs y) :
    SysTransition.History.Safe.Proof 5 y (ResolveFailed rs y.ram y.regs[0]) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20503e rfl sameMx) with
    [sp,Direct.Form.add8]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205042 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205043 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205045 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205046 rfl sameMx)
    0x2019b0 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · first | exact h.retWord | simpa [sp] using h.retWord
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (try simp [sp,h.argv,h.envp,h.r15])
  all_goals first | exact h.bxWord | exact h.r14Word | exact h.bpWord | exact h.retWord

theorem cmp_eq4 (a b : Addr) : condHolds 4#4 (cmpSpec a b) = (a == b) :=
  PrepParams.cmp_je _ _

theorem resolveNoEnt {rs : Direct.ProcessRun.Regs} {y : View} (h : ResolveReturned rs y)
    (zero : y.regs[0] = 0) (none : memLoad y.ram 0x123fe7c 32 = 0xffffffff) :
    SysTransition.History.Safe.Proof 13 y
      (ResolveFailed rs y.ram 0xfffffffffffffffe) := by
  have sp := h.sp
  have bp := h.bp
  have none' : memLoad y.ram (0x123fe7c#64) 32 = 0xffffffff := none
  apply AvoidCert.bind (n := 8) (k := 5) (Q := fun z => AtEpilogue rs z ∧
    z.regs[0] = 0xfffffffffffffffe ∧ z.ram = y.ram)
  · apply AvoidCert.atPc h.pc
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205039 rfl sameMx) with [sp]
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20503c rfl sameMx) 0x205047
      0x20503e (by decide +kernel) rfl (by decide) rfl ?_
    split
    case isFalse hz =>
      exfalso
      simp [StatusFlags.ofRFLAGS_store,test_z,test_z',zero] at hz
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205047 rfl sameMx) with [sp,bp]
    · slot_guard [sp,bp]
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20504a rfl sameMx) with [sp]
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20504f rfl sameMx) with [sp]
    refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip205052 rfl sameMx) 0x20509c
      0x205054 (by decide +kernel) rfl (by decide) rfl ?_
    split
    case isFalse hz =>
      exfalso
      simp [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,cmp_eq4,bp,none,none'] at hz
    slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip20509c rfl sameMx) with [sp]
    refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2050a3 rfl sameMx) 0x20503e
      (by decide +kernel) (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals (try simp [sp,h.argv,h.envp,h.r15])
    all_goals first | exact h.bxWord | exact h.r14Word | exact h.bpWord | exact h.retWord
  · rintro z ⟨ep,ax,ram⟩
    have e := resolveEpilogue ep
    rw [ax,ram] at e
    exact e

theorem jne4 {w : Nat} (x y : BitVec w) : condHolds 5#4 (cmpSpec x y) = !(x == y) :=
  Direct.neq_branch x y

theorem ne_none (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 32 n).setWidth 64 == (0xffffffff#64 : Addr)) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  simp at this
  omega

theorem resolveNotReg {rs : Direct.ProcessRun.Regs} {y : View} (h : ResolveReturned rs y)
    (zero : y.regs[0] = 0) {n : Nat} (hn : n < 256)
    (hino : memLoad y.ram (0x123fe7c#64) 32 = BitVec.ofNat 32 n)
    (reg : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr n + 16#64) 32) ≠ 0x8000) :
    SysTransition.History.Safe.Proof 17 y
      (ResolveFailed rs y.ram 0xfffffffffffffff3) := by
  have sp := h.sp
  have bp := h.bp
  apply AvoidCert.bind (n := 12) (k := 5) (Q := fun z => AtEpilogue rs z ∧
    z.regs[0] = 0xfffffffffffffff3 ∧ z.ram = y.ram)
  · apply AvoidCert.atPc h.pc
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
    rotate_left
    next hz =>
      exfalso
      simp [StatusFlags.ofRFLAGS_store,jne4,Direct.UserAlloc.and_value] at hz
      exact reg hz
    apply AvoidCert.done
    refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals (try simp [sp,h.argv,h.envp,h.r15])
    all_goals first | exact h.bxWord | exact h.r14Word | exact h.bpWord | exact h.retWord
  · rintro z ⟨ep,ax,ram⟩
    have e := resolveEpilogue ep
    rw [ax,ram] at e
    exact e

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
