import Kernel.Proofs.ProcessFilesBulk
import Kernel.Proofs.UserCopyExecTrack

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCertX InStack tameX_auto bool_true_rfl mxField_rfl magicJccX)
open Kernel.Proofs.Direct.ProcRecovery.Magic (cmpByte)
namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure MagicPairX (pc a next : Addr) (v : BitVec 8) : Prop where
  run : ∀ {x : View}, x.pc = pc → SCertU 2 x (fun y =>
    y.pc = (if memLoad x.ram a 8 = v then next else 0x206198) ∧ y.regs = x.regs ∧ y.ram = x.ram)

structure MagicChainX (pc dst : Addr) where
  valid : Ram → Bool
  cost : Ram → Nat
  run : ∀ {x : View}, x.pc = pc →
    SCertU (cost x.ram) x (SlotModel.ProcRecovery.Magic.Post dst (valid x.ram) x)

private theorem lastSite {x : View} {Q : View → Prop} (off : awayEntries x.pc = true)
    (h : SCertX 1 x Q) : SCertU 1 x Q := by
  cases h with
  | issue site ip g safe checkedSite next =>
    refine .issue site ip g safe ⟨checkedSite,ip ▸ off⟩ fun s => ?_
    cases next s with
    | done q => exact .done q

theorem MagicPairX.ofSlot {pc a mid next : Addr} {disp jump : BitVec 32} {v : UInt8}
    (cmp : SlotModel.Site pc (cmpByte (.rip disp) v)) (jne : SlotModel.Site mid (Form.jcc32 5 jump))
    (ea : pc+7+disp.signExtend 64 = a) (afterCmp : pc+7 = mid)
    (dest : mid+6+jump.signExtend 64 = 0x206198) (fall : mid+6 = next)
    (offCmp : (pc != FsRun.lm.rxCopyEntryPc && awayEntries pc) = true)
    (offJne : (mid != FsRun.lm.rxCopyEntryPc && awayEntries mid) = true)
    (inp : Inside Direct.Inputs a 1) : MagicPairX pc a next v.toBitVec := by
  simp only [Bool.and_eq_true] at offCmp offJne
  constructor
  intro x ip
  refine SCertU.issue cmp ip ?_ (fun _ => InStack.nil)
    ⟨tameX_auto cmp bool_true_rfl mxField_rfl offCmp.1,offCmp.2⟩ fun _ => ?_
  · change Inside Direct.Inputs (x.pc+7+disp.signExtend 64) 1
    rw [ip,ea]
    exact inp
  change SCertU 1 ⟨x.pc+7,x.regs,(cmpSpec (memLoad x.ram
    (x.pc+7+disp.signExtend 64) 8) (v.toBitVec.signExtend 8)).store x.flags,x.ram⟩ _
  rw [ip,ea,afterCmp]
  refine lastSite offJne.2 (magicJccX jne 0x206198 next dest fall (by decide) rfl
    offJne.1 (.done ⟨?_,rfl,rfl⟩))
  have ne (b c : BitVec 8) : condHolds 5#4 (cmpSpec b c) = !(b == c) := neq_branch b c
  simp [ne]

def MagicPairX.thenCheck {pc a next dst : Addr} {v : BitVec 8}
    (test : MagicPairX pc a next v) (tail : MagicChainX next dst) : MagicChainX pc dst where
  valid m := (memLoad m a 8 == v) && tail.valid m
  cost m := if memLoad m a 8 = v then 2 + tail.cost m else 2
  run := by
    intro x ip
    by_cases e : memLoad x.ram a 8 = v
    · rw [ite_eq_left e,beq_iff_eq.mpr e,Bool.true_and]
      refine SCertU.bind (test.run ip) ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_left e] at p
      have t := tail.run p
      rw [m] at t
      exact SCertU.bind (m := 0) t fun z hz => .done ⟨hz.pc,hz.regs.trans r,hz.ram.trans m⟩
    · rw [ite_eq_right e,beq_eq_false_iff_ne.mpr e,Bool.false_and]
      refine SCertU.bind (m := 0) (test.run ip) ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_right e] at p
      exact .done ⟨p,r,m⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.ExecValidationReplay [
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicPairX =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicPairX,
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicPairX.ofSlot =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicPairX.ofSlot,
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicPairX.thenCheck =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicPairX.thenCheck,
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicChainX =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicChainX,
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicChainX.mk =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicChainX.mk,
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicChainX.run =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicChainX.run,
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicChainX.cost =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicChainX.cost,
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.MagicChainX.valid =>
    Kernel.Proofs.Direct.SlotModel.StackCopy.Files.ExecValidation.MagicChainX.valid,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markTrack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markTrack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markStack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.rec => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.rec,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.bind => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.bind,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.issue => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.issue,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.done => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.done,
  Kernel.Proofs.Direct.SlotModel.StackCopy.awayEntries => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.awayEntries,
  Kernel.Proofs.Direct.SlotModel.StackCopy.CopySite => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.CopySite,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issue => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issue,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.done => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.rec => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.rec,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.original => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.original,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.bind => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.weaken => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memory => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memory,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOp => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOp,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOpX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOpX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issueX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issueX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.iterate => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.iterate,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.ofStack => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.ofStack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.self => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.self,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.atPc => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.atPc,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.keep => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.keep,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.journal_outside => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.journal_outside
] in
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.ProcRecovery.Validate.validateExecS
