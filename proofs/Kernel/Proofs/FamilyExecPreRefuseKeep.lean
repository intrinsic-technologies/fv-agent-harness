import Kernel.Proofs.FamilyExecPreArgvFull
import Kernel.Proofs.FamilyExecPreEnvpStr
import Kernel.Proofs.FamilyExecPreEnvpPtr
import Kernel.Proofs.FamilyExecPreValidate
import Kernel.Proofs.FamilyExecPreArgvNext

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem ptrFaultK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} (h : PtrReturned rs k z)
    (nz : z.regs[0] ≠ 0) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 9 z (fun y => AtRefusal rs 0xfffffffffffffff2 y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a05 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a08 rfl sameMx) 0x201a20
    0x201a0a (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z'] at hz
    exact nz hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a0a rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a11 rfl sameMx) with [sp]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a13 rfl sameMx) 0x201aa4
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa6 rfl sameMx) 0x201ac0
    0x201aa8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac0 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac3 rfl sameMx) 0x201ace
    0x201ac5 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Frame.refl _⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

theorem ptrTooManyK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} {p : Addr}
    (h : PtrReturned rs k z) (zero : z.regs[0] = 0) (ptr : memLoad z.ram 0x123fec0 64 = p)
    (some : p ≠ 0) (full : 31 < (vecCount z.ram).toNat) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 17 z (fun y => AtRefusal rs 0xffffffffffffffea y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  have bp := h.bp
  have ptr' : memLoad z.ram (0x123fec0#64) 64 = p := ptr
  have full' : 31 < (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32).toNat :=
    full
  have cond : condHolds 6 (cmpSpec (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32)
      (31#32)) = false := by
    rw [PrepParams.cmp_jbe]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    simpa using full'
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a05 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a08 rfl sameMx) 0x201a20
    0x201a0a (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',zero] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a20 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a24 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a27 rfl sameMx) 0x201a48
    0x201a29 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',bp,ptr,ptr'] at hz
    exact some hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a29 rfl sameMx) with
    [sp,Direct.Form.load32X,Direct.Form.zeroLoad,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a30 rfl sameMx) with
    [sp,Direct.Form.addLoad32X,Direct.Form.add_value,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a37 rfl sameMx) with
    [sp,Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,
      Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a3b rfl sameMx) 0x201a4f
    0x201a3d (by decide +kernel) rfl (by decide) rfl ?_
  split
  all_goals first
    | (exfalso
       rename_i hz
       simp only [StatusFlags.ofRFLAGS_store] at hz
       rw [cond] at hz
       exact Bool.false_ne_true hz)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a3d rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a44 rfl sameMx) with [sp]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a46 rfl sameMx) 0x201aa0
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa0 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa6 rfl sameMx) 0x201ac0
    0x201aa8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac0 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac3 rfl sameMx) 0x201ace
    0x201ac5 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Frame.refl _⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

theorem strFaultK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} (h : StrReturned rs k z)
    (neg : z.regs[0].msb = true) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 9 z (fun y => AtRefusal rs z.regs[0] y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  have bp := h.bp
  have nz : z.regs[0] ≠ 0 := by
    intro e
    rw [e] at neg
    exact absurd neg (by decide)
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a6d rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a70 rfl sameMx) 0x201a9b
    0x201a72 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_js,test_js4,neg] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a9b rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a9d rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa0 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa6 rfl sameMx) 0x201ac0
    0x201aa8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac0 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac3 rfl sameMx) 0x201ace
    0x201ac5 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
    first | exact nz hz | simp_all
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Frame.refl _⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

set_option maxRecDepth 65536 in
theorem strFullK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} (h : StrCounted rs k z)
    (pos : z.regs[0].msb = false) (full : k + 1 = 32) (room : (vecCount z.ram).toNat ≤ 31)
    (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 20 z (fun y => AtRefusal rs 0xffffffffffffffea y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  have bp := h.bp
  have cnt := h.count
  have last : BitVec.ofNat 64 (8*(k+1)) = 256#64 := by rw [full]; try rfl
  have st := stroff_addr _ room
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a6d rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a70 rfl sameMx) 0x201a9b
    0x201a72 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_js,test_js4,pos] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a72 rfl sameMx) with [sp,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a79 rfl sameMx) with
    [sp,Direct.Form.move32X,cnt]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a7c rfl sameMx) with [sp,View.ea]
  · exact stroff_guard st
  · exact protectedGlobal st.1 st.2
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a84 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a87 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a8a rfl sameMx) with [sp,View.ea]
  · slot_guard [sp]
  · apply protectedGlobal <;> decide
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a91 rfl sameMx) with
    [sp,FsRecovery.Fork.incMem32,View.ea]
  · slot_guard [sp]
  · apply protectedGlobal <;> decide
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a97 rfl sameMx) with
    [sp,Direct.PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a99 rfl sameMx) 0x201aa0
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa0 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa6 rfl sameMx) 0x201ac0
    0x201aa8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  all_goals first
    | (exfalso
       rename_i hz
       simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
         X86Proofs.byteRegGpr,gprIndex,Direct.PrepParams.byteWrite,
         Direct.PrepParams.low_byte] at hz
       done)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa8 rfl sameMx) with
    [sp,h.index,Direct.Form.add8,idx_succ]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aac rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ab3 rfl sameMx)
    0x2019f0 0x201ab9 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,cmpBranchNotEqual,last] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ab9 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac0 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ac3 rfl sameMx) 0x201ace
    0x201ac5 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  rotate_right
  · have sv := stroff_val _ room
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
      ?_ ?_) ?_ ?_) ?_ ?_
    all_goals first
      | omega
      | decide
      | (intro p hp lo hi
         try simp only [BitVec.toNat_ofNat] at lo hi
         rcases hp with hp | hp
         · unfold Window at hp
           omega
         · exact hp (.inr (.inl ⟨by omega,by omega⟩)))
  · simp [sp]
  · simp
  all_goals (repeat rw [frame_load])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord
    | omega
    | (simp; done)
    | (simp <;> omega)

theorem envPtrFaultK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View}
    (h : EnvPtrReturned rs k z) (nz : z.regs[0] ≠ 0) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 9 z (fun y => AtRefusal rs 0xfffffffffffffff2 y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b14 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b17 rfl sameMx) 0x201b30
    0x201b19 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z'] at hz
    exact nz hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b19 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b20 rfl sameMx) with [sp]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b22 rfl sameMx) 0x201bb4
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb6 rfl sameMx) 0x201bd5
    0x201bb8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd5 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd8 rfl sameMx)
    0x201ace 0x201bde (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Frame.refl _⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

theorem envTooManyK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} {p : Addr}
    (h : EnvPtrReturned rs k z) (zero : z.regs[0] = 0) (ptr : memLoad z.ram 0x123fec0 64 = p)
    (some : p ≠ 0) (full : 31 < (vecCount z.ram).toNat) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 17 z (fun y => AtRefusal rs 0xffffffffffffffea y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  have bp := h.bp
  have ptr' : memLoad z.ram (0x123fec0#64) 64 = p := ptr
  have full' : 31 < (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32).toNat :=
    full
  have cond : condHolds 6 (cmpSpec (memLoad z.ram (0x210b14#64) 32 + memLoad z.ram (0x210b10#64) 32)
      (31#32)) = false := by
    rw [PrepParams.cmp_jbe]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    simpa using full'
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b14 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b17 rfl sameMx) 0x201b30
    0x201b19 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',zero] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b30 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b34 rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b37 rfl sameMx) 0x201b58
    0x201b39 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_z,test_z',bp,ptr,ptr'] at hz
    exact some hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b39 rfl sameMx) with
    [sp,Direct.Form.load32X,Direct.Form.zeroLoad,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b40 rfl sameMx) with
    [sp,Direct.Form.addLoad32X,Direct.Form.add_value,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b47 rfl sameMx) with
    [sp,Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,
      Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b4b rfl sameMx) 0x201b5f
    0x201b4d (by decide +kernel) rfl (by decide) rfl ?_
  split
  all_goals first
    | (exfalso
       rename_i hz
       simp only [StatusFlags.ofRFLAGS_store] at hz
       rw [cond] at hz
       exact Bool.false_ne_true hz)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b4d rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b54 rfl sameMx) with [sp]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b56 rfl sameMx) 0x201bb0
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb0 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb6 rfl sameMx) 0x201bd5
    0x201bb8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd5 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd8 rfl sameMx)
    0x201ace 0x201bde (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Frame.refl _⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

theorem envStrFaultK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View}
    (h : EnvStrReturned rs k z) (neg : z.regs[0].msb = true) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 9 z (fun y => AtRefusal rs z.regs[0] y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  have bp := h.bp
  have nz : z.regs[0] ≠ 0 := by
    intro e
    rw [e] at neg
    exact absurd neg (by decide)
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b7d rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b80 rfl sameMx) 0x201bab
    0x201b82 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_js,test_js4,neg] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bab rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bad rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb0 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb6 rfl sameMx) 0x201bd5
    0x201bb8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
      X86Proofs.byteRegGpr,gprIndex] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd5 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd8 rfl sameMx)
    0x201ace 0x201bde (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
    first | exact nz hz | simp_all
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,Frame.refl _⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

set_option maxRecDepth 65536 in
theorem envStrFullK {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View}
    (h : EnvStrCounted rs k z) (pos : z.regs[0].msb = false) (full : k + 1 = 32)
    (room : (vecCount z.ram).toNat ≤ 31) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 21 z (fun y => AtRefusal rs 0xffffffffffffffea y ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have last : BitVec.ofNat 64 (8*(k+1)) = 256#64 := by rw [full]; try rfl
  have sp := h.sp
  have bp := h.bp
  have cnt := h.count
  have st := stroff_addr _ room
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b7d rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b80 rfl sameMx) 0x201bab
    0x201b82 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_js,test_js4,pos] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b82 rfl sameMx) with [sp,View.ea]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b89 rfl sameMx) with
    [sp,Direct.Form.move32X,cnt]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b8c rfl sameMx) with [sp,View.ea]
  · exact stroff_guard st
  · exact protectedGlobal st.1 st.2
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b94 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b97 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201b9a rfl sameMx) with [sp,View.ea]
  · slot_guard [sp]
  · apply protectedGlobal <;> decide
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ba1 rfl sameMx) with
    [sp,FsRecovery.Fork.incMem32,View.ea]
  · slot_guard [sp]
  · apply protectedGlobal <;> decide
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ba7 rfl sameMx) with
    [sp,Direct.PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ba9 rfl sameMx) 0x201bb0
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb0 rfl sameMx) with
    [sp,bp,BitVec.reduceAdd]
  · slot_guard [sp,bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb4 rfl sameMx) with
    [sp,Direct.Form.test8]
  all_goals try (first | trivial | slot_guard [sp])
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb6 rfl sameMx) 0x201bd5
    0x201bb8 (by decide +kernel) rfl (by decide) rfl ?_
  split
  all_goals first
    | (exfalso
       rename_i hz
       simp [StatusFlags.ofRFLAGS_store,test8_z,test8_z4,Direct.Form.legacyByte,View.reg,
         X86Proofs.byteRegGpr,gprIndex,Direct.PrepParams.byteWrite,
         Direct.PrepParams.low_byte] at hz
       done)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb8 rfl sameMx) with
    [sp,h.index,Direct.Form.add8,idx_succ]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bbc rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bc3 rfl sameMx)
    0x201b00 0x201bc9 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,cmpBranchNotEqual,last] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bc9 rfl sameMx) with [sp]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd0 rfl sameMx) 0x201bd5
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd5 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bd8 rfl sameMx)
    0x201ace 0x201bde (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  rotate_right
  · have sv := stroff_val _ room
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
      ?_ ?_) ?_ ?_) ?_ ?_
    all_goals first
      | omega
      | decide
      | (intro p hp lo hi
         try simp only [BitVec.toNat_ofNat] at lo hi
         rcases hp with hp | hp
         · unfold Window at hp
           omega
         · exact hp (.inr (.inl ⟨by omega,by omega⟩)))
  · simp [sp]
  · simp
  all_goals (repeat rw [frame_load])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord
    | omega
    | (simp; done)
    | (simp <;> omega)

theorem validateFailK {rs : Direct.ProcessRun.Regs} {z : View} (h : ValidateReturned rs z)
    (nz : z.regs[0] ≠ 0) (sf : SavedFrame rs z.ram) :
    SysTransition.History.Safe.Proof 3 z (fun y => AtRefusal rs z.regs[0] y ∧ y.ram = z.ram ∧
      Frame (fun p => Window 0x123fedc 4 p ∨ ¬ ExecPreScratch p) z.ram y.ram) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c12 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c15 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201c18 rfl sameMx)
    0x201ace 0x201c1e (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32] at hz
    first | exact nz hz | simp_all
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,Frame.refl _⟩
  all_goals (try simp [sp])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
