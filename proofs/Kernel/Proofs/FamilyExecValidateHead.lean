import Kernel.Proofs.RoleLoaderValidateStack
import Kernel.Proofs.NicAdminMacBaseRxCheck
import Kernel.Proofs.NicAdminMacTrackRxCheck
import Kernel.Proofs.FamilyExecSlotStack

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

section MagicX
open Kernel.Proofs.Direct.ProcRecovery.Magic (cmpByte)
open Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic (cmpByte_ok cmpByte_local)

theorem magicJccX {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 32}
    (site : SlotModel.Site pc (Form.jcc32 c d)) (dest fall : Addr)
    (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (rx : (pc != FsRun.lm.rxCopyEntryPc) = true)
    (cont : SCertX n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    SCertX (n+1) x Q := by
  refine SCertX.issue site ip ?_ (fun _ => InStack.nil) (tameX_auto site bool_true_rfl mxField_rfl rx)
    fun _ => ?_
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change SCertX n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 6 + d.signExtend 64 else x.pc+6} Q
    rw [ip,hd,hf]; exact cont

structure MagicPairX (pc a next : Addr) (v : BitVec 8) : Prop where
  run : ∀ {x : View}, x.pc = pc → SCertX 2 x (fun y =>
    y.pc = (if memLoad x.ram a 8 = v then next else 0x206198) ∧ y.regs = x.regs ∧ y.ram = x.ram)

theorem MagicPairX.ofSlot {pc a mid next : Addr} {disp jump : BitVec 32} {v : UInt8}
    (cmp : SlotModel.Site pc (cmpByte (.rip disp) v)) (jne : SlotModel.Site mid (Form.jcc32 5 jump))
    (ea : pc+7+disp.signExtend 64 = a) (afterCmp : pc+7 = mid)
    (dest : mid+6+jump.signExtend 64 = 0x206198) (fall : mid+6 = next)
    (rxCmp : (pc != FsRun.lm.rxCopyEntryPc) = true) (rxJne : (mid != FsRun.lm.rxCopyEntryPc) = true)
    (inp : Inside Direct.Inputs a 1) : MagicPairX pc a next v.toBitVec := by
  constructor
  intro x ip
  refine SCertX.issue cmp ip ?_ (fun _ => InStack.nil) (tameX_auto cmp bool_true_rfl mxField_rfl rxCmp)
    fun _ => ?_
  · change Inside Direct.Inputs (x.pc+7+disp.signExtend 64) 1
    rw [ip,ea]; exact inp
  change SCertX 1 ⟨x.pc+7,x.regs,(cmpSpec (memLoad x.ram
    (x.pc+7+disp.signExtend 64) 8) (v.toBitVec.signExtend 8)).store x.flags,x.ram⟩ _
  rw [ip,ea,afterCmp]
  refine magicJccX jne 0x206198 next dest fall (by decide) rfl rxJne (.done ⟨?_,rfl,rfl⟩)
  have ne (b c : BitVec 8) : condHolds 5#4 (cmpSpec b c) = !(b == c) := neq_branch b c
  simp [ne]

theorem rxSafeCheckElfMagicPrefix : MagicPairX 0x205f7e 0x629580 0x205f8b 0x7f := by
  have cmp : Site 0x205f7e (cmpByte (.rip 0x4235fb) 0x7f) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f85 (Form.jcc32 5 0x20d) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact MagicPairX.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    bool_true_rfl bool_true_rfl
    (show Inside Direct.Inputs 0x629580 1 by direct_bounds)

theorem rxSafeCheckElfMagicE : MagicPairX 0x205f8b 0x629581 0x205f98 0x45 := by
  have cmp : Site 0x205f8b (cmpByte (.rip 0x4235ef) 0x45) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f92 (Form.jcc32 5 0x200) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact MagicPairX.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    bool_true_rfl bool_true_rfl
    (show Inside Direct.Inputs 0x629581 1 by direct_bounds)

theorem rxSafeCheckElfMagicL : MagicPairX 0x205f98 0x629582 0x205fa5 0x4c := by
  have cmp : Site 0x205f98 (cmpByte (.rip 0x4235e3) 0x4c) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f9f (Form.jcc32 5 0x1f3) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact MagicPairX.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    bool_true_rfl bool_true_rfl
    (show Inside Direct.Inputs 0x629582 1 by direct_bounds)

theorem rxSafeCheckElfMagicF : MagicPairX 0x205fa5 0x629583 0x205fb2 0x46 := by
  have cmp : Site 0x205fa5 (cmpByte (.rip 0x4235d7) 0x46) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fac (Form.jcc32 5 0x1e6) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact MagicPairX.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    bool_true_rfl bool_true_rfl
    (show Inside Direct.Inputs 0x629583 1 by direct_bounds)

theorem rxSafeCheckElfClass64 : MagicPairX 0x205fb2 0x629584 0x205fbf 0x2 := by
  have cmp : Site 0x205fb2 (cmpByte (.rip 0x4235cb) 0x2) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fb9 (Form.jcc32 5 0x1d9) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact MagicPairX.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    bool_true_rfl bool_true_rfl
    (show Inside Direct.Inputs 0x629584 1 by direct_bounds)

theorem rxSafeCheckElfLittleEndian : MagicPairX 0x205fbf 0x629585 0x205fcc 0x1 := by
  have cmp : Site 0x205fbf (cmpByte (.rip 0x4235bf) 0x1) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fc6 (Form.jcc32 5 0x1cc) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact MagicPairX.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    bool_true_rfl bool_true_rfl
    (show Inside Direct.Inputs 0x629585 1 by direct_bounds)

structure MagicChainX (pc dst : Addr) where
  valid : Ram → Bool
  cost : Ram → Nat
  run : ∀ {x : View}, x.pc = pc →
    SCertX (cost x.ram) x (SlotModel.ProcRecovery.Magic.Post dst (valid x.ram) x)

def MagicChainX.stop (dst : Addr) : MagicChainX dst dst :=
  ⟨fun _ => true,fun _ => 0,fun ip => .done ⟨ip,rfl,rfl⟩⟩

def MagicPairX.thenCheck {pc a next dst : Addr} {v : BitVec 8}
    (test : MagicPairX pc a next v) (tail : MagicChainX next dst) : MagicChainX pc dst where
  valid m := (memLoad m a 8 == v) && tail.valid m
  cost m := if memLoad m a 8 = v then 2 + tail.cost m else 2
  run := by
    intro x ip
    by_cases e : memLoad x.ram a 8 = v
    · rw [ite_eq_left e,beq_iff_eq.mpr e,Bool.true_and]
      refine RulesX.bind (test.run ip) ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_left e] at p
      have t := tail.run p
      rw [m] at t
      exact RulesX.bind (m := 0) t fun z hz => .done ⟨hz.pc,hz.regs.trans r,hz.ram.trans m⟩
    · rw [ite_eq_right e,beq_eq_false_iff_ne.mpr e,Bool.false_and]
      refine RulesX.bind (m := 0) (test.run ip) ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_right e] at p
      exact .done ⟨p,r,m⟩

def magicChecksX : MagicChainX 0x205f7e 0x205fcc :=
  rxSafeCheckElfMagicPrefix.thenCheck (rxSafeCheckElfMagicE.thenCheck (rxSafeCheckElfMagicL.thenCheck (rxSafeCheckElfMagicF.thenCheck
    (rxSafeCheckElfClass64.thenCheck (rxSafeCheckElfLittleEndian.thenCheck (MagicChainX.stop 0x205fcc))))))

theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic.run
    {x : View} (ip : x.pc = 0x205f7e) :
    SCertX (SlotModel.ProcRecovery.Magic.checks.cost x.ram) x
      (SlotModel.ProcRecovery.Magic.Post 0x205fcc (SlotModel.ProcRecovery.Magic.checks.valid x.ram) x) :=
  magicChecksX.run ip

end MagicX

tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.enter
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.ramfsArgs
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.readStatus
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.leave
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.small
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Header.run
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Count.run
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.start
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.test
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.afterRead
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.reject
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.ramfs
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.readStatus
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.leave

end Kernel.Proofs.Direct.SlotModel.StackCopy
