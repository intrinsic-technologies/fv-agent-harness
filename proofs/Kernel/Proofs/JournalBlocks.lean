import Kernel.Proofs.DirectExtra
import Kernel.Proofs.ColdGuardFill
import Kernel.Proofs.Allocation

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

theorem GuardCert.jcc32 {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 32}
    (site : Site pc (Form.jcc32 c d)) (dest fall : Addr)
    (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : GuardCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change GuardCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 6 + d.signExtend 64 else x.pc+6} Q
    rw [ip,hd,hf]; exact cont

theorem GuardCert.storeRip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d v : BitVec 32}
    {rex : UInt8} (site : Site pc (Form.storeImm rex (.rip d) v)) (a next value : Addr)
    (hd : pc+11+d.signExtend 64 = a) (hf : pc+11 = next) (hv : v.signExtend 64 = value)
    (ip : x.pc = pc) (safe : Inside Workspace a 8) (away : ColdGuard.OffMac a 8)
    (cont : GuardCert n ⟨next,x.regs,x.flags,memStore x.ram a value⟩ Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+11+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change SafeJournal (Write.store (x.pc+11+d.signExtend 64) (v.signExtend 64)).journal
    rw [ip,hd]
    exact SafeJournal.store away.mac away.flag
  · change GuardCert n ⟨x.pc+11,x.regs,x.flags,
      memStore x.ram (x.pc+11+d.signExtend 64) (v.signExtend 64)⟩ Q
    rw [ip,hd,hf,hv]; exact cont

theorem GuardCert.store64Rip {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    {rex : UInt8} {r : BitVec 3} (site : Site pc (Form.store64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Workspace a 8) (away : ColdGuard.OffMac a 8)
    (cont : GuardCert n ⟨next,x.regs,x.flags,memStore x.ram a (x.reg (Form.operandReg rex r))⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change SafeJournal (Write.store (x.pc+7+d.signExtend 64) (x.reg (Form.operandReg rex r))).journal
    rw [ip,hd]
    exact SafeJournal.store away.mac away.flag
  · change GuardCert n ⟨x.pc+7,x.regs,x.flags,
      memStore x.ram (x.pc+7+d.signExtend 64) (x.reg (Form.operandReg rex r))⟩ Q
    rw [ip,hd,hf]; exact cont

theorem SafeJournal.bitmap {j : Nat} {v : Addr} (hj : j < 0x40000) :
    SafeJournal (Write.store (Allocation.bitmap j) v).journal := by
  apply SafeJournal.store <;> unfold Separate <;> rw [Allocation.bitmap_nat hj] <;>
    simp only [BitVec.reduceToNat] <;> omega

theorem SafeJournal.pointer {j : Nat} {v : BitVec 32} (hj : j < 2048) :
    SafeJournal (Write.store (Allocation.pointer j) v).journal := by
  apply SafeJournal.store <;> unfold Separate <;> rw [Allocation.pointer_nat hj] <;>
    simp only [BitVec.reduceToNat] <;> omega

theorem SafeJournal.byteIndex {a : Addr} {i : Nat} {v : BitVec 8}
    (lo : a.toNat + i < 0x62a9c6) :
    SafeJournal (Write.store (a + bump i) v).journal := by
  apply SafeJournal.store <;> unfold Separate bump <;> rw [addr_sum _ _ (by omega)] <;>
    simp only [BitVec.reduceToNat] <;> omega

macro "direct_off_mac" : tactic =>
  `(tactic| (constructor <;> unfold Separate <;> simp <;> omega))

macro "direct_safe_journal " "[" facts:term,* "]" : tactic => `(tactic|
  (first
    | exact SafeJournal.nil
    | (try direct_normalize
       try direct_wide
       try direct_regs [Form.orMem64,Form.storeImm8,Form.storeImm32,Form.store32X,
          Form.store8X,Form.store8,Form.mulImm32,Form.mul_value,Form.shiftCL,$facts,*]
       try simp only [$[$facts:term],*]
       first
       | (apply SafeJournal.bitmap; omega)
       | (apply SafeJournal.pointer; omega)
       | (apply SafeJournal.byteIndex; simp only [BitVec.reduceToNat]; omega)
       | guard_stores [$facts,*])))

macro "journal_direct_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   case refine_3 => direct_safe_journal [$facts,*]
   all_goals try direct_normalize))

macro "journal_wide_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_wide; done)
   case refine_3 => direct_safe_journal [$facts,*]
   all_goals try direct_wide))

macro "journal_read_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (journal_wide_step $site with [$facts,*]
   all_goals try simp (disch := first | decide +kernel | omega)
     [$[$facts:term],*]))

macro "journal_direct_return " site:term:max " to " target:term:max " with " "[" facts:term,* "]" :
    tactic => `(tactic|
  (refine GuardCert.retTo $site $target (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$facts,*]
   · direct_readback [$facts,*]))

macro "journal_reg_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   case refine_3 => direct_safe_journal [$facts,*]
   all_goals try direct_regs [$facts,*]))

macro "journal_extra_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (journal_reg_step $site with [Form.subImm8,Form.imm32X,Form.mulImm32,Form.shiftCL,
    Form.storeImm8,Form.storeImm32,Form.store32X,Form.cmpMem8,Form.orMem64,
    Form.mul_value,Form.sub_value,$facts,*]))

macro "journal_byte_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   case refine_3 => direct_safe_journal [$facts,*]
   all_goals try direct_regs [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,$facts,*]))

macro "journal_direct_jcc " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine GuardCert.jcc $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

macro "journal_direct_jcc32 " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine GuardCert.jcc32 $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

macro "journal_direct_call " site:term:max " to " target:term:max " return " ret:term:max
    " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.call $site $target $ret (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   case refine_2 =>
     try direct_normalize
     simp [$[$facts:term],*]
   all_goals try direct_normalize))

end Kernel.Proofs.Direct.NicExec
