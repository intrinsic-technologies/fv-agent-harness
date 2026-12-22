import Kernel.Proofs.FamilyExecPreDataStore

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

set_option maxRecDepth 65536 in
theorem strNextData {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View} (h : StrCounted rs k z)
    (pos : z.regs[0].msb = false) (more : k + 1 < 32) (room : (vecCount z.ram).toNat ≤ 31)
    (ew : memLoad z.ram 0x123fee0 64 = rs[1]) (pending : PendingData false z) :
    SysTransition.History.Safe.Proof 17 z (fun y => ∃ m, AtLoop rs m (k+1) y ∧
      Frame (fun p => ¬ Window 0x210b10 4 p ∧ ¬ Window 0x210b18 8 p ∧
        ¬ Window 0x211b20 0x100 p) z.ram m ∧
      memLoad m 0x210b18 64 = z.regs[0] + memLoad z.ram 0x210b18 64 + 1 ∧
      y.regs[13] = rs[1] ∧ LoopData false m) := by
  have sp := h.sp
  have bp := h.bp
  have cnt := h.count
  have st := stroff_addr _ room
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a6d rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201a70 rfl sameMx) 0x201a9b
    0x201a72 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,test_js4,pos] at hz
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
       simp [StatusFlags.ofRFLAGS_store,test8_z4,Direct.Form.legacyByte,View.reg,
         X86Proofs.byteRegGpr,gprIndex,
         Direct.PrepParams.low_byte] at hz
       done)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aa8 rfl sameMx) with
    [sp,h.index,Direct.Form.add8,idx_succ]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201aac rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201ab3 rfl sameMx)
    0x2019f0 0x201ab9 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    have e : BitVec.ofNat 64 (8*(k+1)) = 256#64 := by
      simpa [StatusFlags.ofRFLAGS_store,cmpBranchNotEqual] using hz
    have := congrArg BitVec.toNat e
    simp at this
    omega
  apply AvoidCert.done
  refine ⟨_,⟨rfl,?_,?_,?_,?_,?_,rfl⟩,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [bp]
  · simp [h.bx]
  · simp [h.argv]
  · simp
  · have sv := stroff_val _ room
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
      ?_ ?_) ?_ ?_) ?_ ?_
    · omega
    · intro p hp lo hi
      exact hp.2.2 ⟨by omega,by omega⟩
    · decide
    · intro p hp lo hi
      simp only [BitVec.toNat_ofNat] at lo hi
      exact hp.2.1 ⟨by omega,by omega⟩
    · decide
    · intro p hp lo hi
      simp only [BitVec.toNat_ofNat] at lo hi
      exact hp.1 ⟨by omega,by omega⟩
  · direct_readback [sp]
  · try simp
    repeat rw [stack_load]
    all_goals first | exact ew | omega | (simp; done) | (simp <;> omega)
  · simpa (disch := decide +kernel) [dataStores,dataSlot,read_past] using pending.next room

set_option maxRecDepth 65536 in
theorem envStrNextData {rs : Direct.ProcessRun.Regs} {k : Nat} {z : View}
    (h : EnvStrCounted rs k z) (pos : z.regs[0].msb = false) (more : k + 1 < 32)
    (room : (vecCount z.ram).toNat ≤ 31) (pending : PendingData true z) :
    SysTransition.History.Safe.Proof 17 z (fun y => ∃ m, AtEnvLoop rs m (k+1) y ∧
      Frame (fun p => ¬ Window 0x210b14 4 p ∧ ¬ Window 0x210b18 8 p ∧
        ¬ Window 0x211b20 0x100 p) z.ram m ∧
      memLoad m 0x210b18 64 = z.regs[0] + memLoad z.ram 0x210b18 64 + 1 ∧
      LoopData true m) := by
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
    simp [StatusFlags.ofRFLAGS_store,test_js4,pos] at hz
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
       simp [StatusFlags.ofRFLAGS_store,test8_z4,Direct.Form.legacyByte,View.reg,
         X86Proofs.byteRegGpr,gprIndex,
         Direct.PrepParams.low_byte] at hz
       done)
    | skip
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bb8 rfl sameMx) with
    [sp,h.index,Direct.Form.add8,idx_succ]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bbc rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip201bc3 rfl sameMx)
    0x201b00 0x201bc9 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    have e : BitVec.ofNat 64 (8*(k+1)) = 256#64 := by
      simpa [StatusFlags.ofRFLAGS_store,cmpBranchNotEqual] using hz
    have := congrArg BitVec.toNat e
    simp at this
    omega
  apply AvoidCert.done
  refine ⟨_,⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩,?_,?_,?_⟩
  · simp [sp]
  · simp [bp]
  · simp [h.bx]
  · try simp
    repeat rw [stack_load]
    all_goals first | exact h.envpWord | omega | (simp; done) | (simp <;> omega)
  · simp [h.slot]
  · simp
  · have sv := stroff_val _ room
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
      ?_ ?_) ?_ ?_) ?_ ?_
    · omega
    · intro p hp lo hi
      exact hp.2.2 ⟨by omega,by omega⟩
    · decide
    · intro p hp lo hi
      simp only [BitVec.toNat_ofNat] at lo hi
      exact hp.2.1 ⟨by omega,by omega⟩
    · decide
    · intro p hp lo hi
      simp only [BitVec.toNat_ofNat] at lo hi
      exact hp.1 ⟨by omega,by omega⟩
  · direct_readback [sp]
  · simpa (disch := decide +kernel) [dataStores,dataSlot,read_past] using pending.next room

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
