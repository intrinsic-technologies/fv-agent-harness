import Kernel.Proofs.ProcessFilesOpenEffectParentSpec

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoUid)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Paths (callerUid)
open Paths.Remove (deniedMask)

variable {K : Addr → Prop} {x : View} {i d : Nat}

theorem nzTest {n : Nat} (af : Bool) (a b : BitVec n) :
    condHolds 5 (testSpec af a b) = !(a &&& b == 0) := rfl

theorem neCmp {n : Nat} (a b : BitVec n) :
    condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch a b

set_option maxRecDepth 65536 in
theorem parentTest (hd : d < 256) {p : Fin 16} (pc : x.pc = 0x203d7c)
    (si : x.regs[6] = BitVec.ofNat 64 (8296*d)) (proc : x.regs[14] = Direct.ProcessRun.entryAddr p) :
    OtherCert K 10 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203dae) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ KeepsRegs [0,1,8] x.regs y.regs ∧ y.ram = x.ram ∧
      y.regs[1].setWidth 32 = callerUid p x.ram ∧
      (y.pc = 0x203dae → deniedMask p x.ram d &&& 3 = 0)) := by
  have r8 (x : View) : (Direct.Form.ImmMode.rex 0x41).byte 0xc0 x = x.regs[8].setWidth 8 := rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d7c rfl unchanged rfl) with [proc,Direct.Form.load32X,Direct.Form.zeroLoad,View.ea]
  · first
      | exact ProcessRun.proc_input p (off := 700) (n := 4) (by decide)
      | slot_guard [proc]
  slot_avoid_step (markOther _ _ OpenGap.ip203d83 rfl unchanged rfl) with [si,Open.Mode.modeEa]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hd).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ OpenGap.ip203d89 rfl unchanged rfl) with [Direct.Form.move32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d8c rfl unchanged rfl) with [Direct.Form.shr32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d90 rfl unchanged rfl) with [si,Resolve.uidEa,Direct.UserMap.cmpMem32Reg,View.ea]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hd).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ FamilySample.ip203d96 rfl unchanged rfl) with [Direct.PrepMap.cmov32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d9a rfl unchanged rfl) with [Direct.Form.not32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d9d rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203da4 rfl unchanged rfl) with [Direct.Form.testF6,r8]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203da8 rfl unchanged rfl) 0x203efe 0x203dae
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl,?_,?_⟩
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),eq_false (show (1:Nat) ≠ j by omega),eq_false (show (8:Nat) ≠ j by omega),↓reduceIte]

  · simp [callerUid,fieldAddr]
  · have passedMask (v : BitVec 8)
        (h : (if v &&& 3 = 0 then 0x203dae else 0x203efe : Addr) = 0x203dae) :
        v &&& 3 = 0 := by
      split at h
      · assumption
      exact absurd h (by decide)
    intro passed
    simp only [StatusFlags.ofRFLAGS_store,nzTest,Bool.not_eq_true',beq_eq_false_iff_ne,
      ite_not] at passed
    have mask := passedMask _ passed
    simp [neCmp,deniedMask,Resolve.searchBits,inoUid,inoMode,callerUid,fieldAddr] at mask ⊢
    exact mask

theorem parentPermission : ParentTest := by
  intro K x d hd p pc si proc
  exact parentTest hd pc si proc

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
