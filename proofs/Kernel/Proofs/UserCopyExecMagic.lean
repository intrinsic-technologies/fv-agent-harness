import Kernel.Proofs.FamilyExecValidateHead
import Kernel.Proofs.UserCopyTrackReplay

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCertX SCertU awayEntries InStack tameX_auto bool_true_rfl mxField_rfl magicJccX)
open Kernel.Proofs.Direct.ProcRecovery.Magic (cmpByte)
namespace Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy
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

private theorem awayRx {pc : Addr} (h : awayEntries pc = true) :
    (pc != FsRun.lm.rxCopyEntryPc) = true := by
  simp only [awayEntries,Bool.and_eq_true] at h
  exact h.1.1.2

private theorem lastSite {x : View} {Q : View → Prop} (off : awayEntries x.pc = true)
    (h : SCertX 1 x Q) : SCertU 1 x Q := by
  cases h with
  | issue site ip g safe tame next =>
    refine .issue site ip g safe ⟨tame,ip ▸ off⟩ fun s => ?_
    cases next s with
    | done q => exact .done q

theorem MagicPairX.ofSlot {pc a mid next : Addr} {disp jump : BitVec 32} {v : UInt8}
    (cmp : SlotModel.Site pc (cmpByte (.rip disp) v)) (jne : SlotModel.Site mid (Form.jcc32 5 jump))
    (ea : pc+7+disp.signExtend 64 = a) (afterCmp : pc+7 = mid)
    (dest : mid+6+jump.signExtend 64 = 0x206198) (fall : mid+6 = next)
    (offCmp : awayEntries pc = true) (offJne : awayEntries mid = true)
    (inp : Inside Direct.Inputs a 1) : MagicPairX pc a next v.toBitVec := by
  constructor
  intro x ip
  refine SCertU.issue cmp ip ?_ (fun _ => InStack.nil)
    ⟨tameX_auto cmp bool_true_rfl mxField_rfl (awayRx offCmp),offCmp⟩ fun _ => ?_
  · change Inside Direct.Inputs (x.pc+7+disp.signExtend 64) 1
    rw [ip,ea]
    exact inp
  change SCertU 1 ⟨x.pc+7,x.regs,(cmpSpec (memLoad x.ram
    (x.pc+7+disp.signExtend 64) 8) (v.toBitVec.signExtend 8)).store x.flags,x.ram⟩ _
  rw [ip,ea,afterCmp]
  refine lastSite offJne (magicJccX jne 0x206198 next dest fall (by decide) rfl
    (awayRx offJne) (.done ⟨?_,rfl,rfl⟩))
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

end Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopy
