import Harness.Proofs.VmMmapFrame
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

open Kernel.Spec.PageTable

def baseFixed (v flags : Word) := v.toNat < hugeVaBase ∧ mapFixed flags
instance (v flags : Word) : Decidable (baseFixed v flags) := by unfold baseFixed; infer_instance

def baseScan (len flags : Word) := len.toNat < hugePageSize ∧ ¬mapFixed flags
instance (len flags : Word) : Decidable (baseScan len flags) := by unfold baseScan; infer_instance

theorem modeFlag (o : Ordinary r) (h : Here r l root p)
    (part : Slice p [0x45,0x85,0xe4]) (mode : R r l 12 = fixedArg w) :
    Keep r l root (p+3) ∧ cc (stage r (l+1)) 4 = decide (¬mapFixed w) ∧
    cc (stage r (l+1)) 5 = decide (mapFixed w) := by
  obtain ⟨t,z⟩ := fixedTest o h part
  rw [mode,fixedArg] at z
  refine ⟨t,z.trans ?_,?_⟩
  · by_cases e : mapFixed w
    · rw [ite_eq_left e,decide_eq_false (show ¬¬mapFixed w from fun h => h e)]; decide
    · rw [ite_eq_right e,decide_eq_true e]; decide
  · rw [cc,condHolds_5,←condHolds_4,←cc,z]
    by_cases e : mapFixed w
    · rw [ite_eq_left e,decide_eq_true e]; decide
    · rw [ite_eq_right e,decide_eq_false e]; decide

theorem mmapBranch (o : Ordinary r) (a : AnonArgs r k l root 0x20b72e slot sp ret)
    (si : R r l 6 = R r k 6) :
    ∃ m, AnonArgs r k m root
      (if baseFixed (R r k 6) (R r k 8) then 0x20b744 else 0x20b7f6) slot sp ret := by
  have b : Put r l root 0x20b731 0 (R r l 6) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xf0 (by decide) rfl bytes20b72e)
  obtain ⟨shift,nz⟩ := Trap.shr64Imm8Step o b.atEnd.dest 0x48 0xe8 33
    (by decide) rfl rfl bytes20b731
  have c : Put r (l+1) root 0x20b735 0 (R r (l+1) 0 >>> 33) := put b.atEnd.bank shift
  have z : cc (stage r (l+2)) 5 = !(decide ((R r k 6).toNat < hugeVaBase)) := by
    have he : cc (stage r (l+2)) 5 = !((R r (l+1) 0 >>> 33) == 0) := nz (by decide)
    rw [he,b.val,si]
    apply congrArg Bool.not
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,hugeBaseTest]
  have eq (j : BitVec 5) (hj : callee j) : R r (l+2) j = R r l j := by
    have ne : j ≠ 0 := by intro e; subst j; exact absurd hj (by unfold callee; decide)
    rw [c.other j ne,b.other j ne]
  by_cases small : (R r k 6).toNat < hugeVaBase
  case neg =>
    rw [ite_eq_right (show ¬baseFixed (R r k 6) (R r k 8) from fun t => small t.1)]
    have d : Keep r (l+2) root 0x20b7f6 := keep c.atEnd.bank
      (cond32 o c.atEnd.dest 5 0xbb true (by rw [z,decide_eq_false small]; rfl) bytes20b735 (by decide))
    exact ⟨_,a.move d.atEnd ((b.trail.trans c.trail).trans d.trail) (fun j hj => (d.regs j).trans (eq j hj))⟩
  have d : Keep r (l+2) root 0x20b73b := keep c.atEnd.bank
    (cond32 o c.atEnd.dest 5 0xbb false (by rw [z,decide_eq_true small]; rfl) bytes20b735 (by decide))
  obtain ⟨e,flag,_⟩ := modeFlag o d.atEnd bytes20b73b
    ((d.regs 12).trans ((eq 12 (by unfold callee; decide)).trans a.mode))
  have f : Keep r (l+4) root (if baseFixed (R r k 6) (R r k 8) then 0x20b744 else 0x20b7f6) := by
    by_cases fixed : mapFixed (R r k 8)
    · rw [ite_eq_left (show baseFixed (R r k 6) (R r k 8) from ⟨small,fixed⟩)]
      exact keep e.atEnd.bank (cond32 o e.atEnd.dest 4 0xb2 false
        (flag.trans (decide_eq_false (fun z => z fixed))) bytes20b73e (by decide))
    · rw [ite_eq_right (show ¬baseFixed (R r k 6) (R r k 8) from fun z => fixed z.2)]
      exact keep e.atEnd.bank (cond32 o e.atEnd.dest 4 0xb2 true
        (flag.trans (decide_eq_true fixed)) bytes20b73e (by decide))
  exact ⟨_,a.move f.atEnd ((((b.trail.trans c.trail).trans d.trail).trans e.trail).trans f.trail)
    (fun j hj => by rw [f.regs,e.regs,d.regs,eq j hj])⟩

theorem mmapSearchBranch (o : Ordinary r) (a : AnonArgs r k l root 0x20b7f6 slot sp ret) :
    ∃ m, AnonArgs r k m root
      (if baseScan (R r k 2) (R r k 8) then 0x20b80c else 0x20b8f0) slot sp ret := by
  obtain ⟨cmp,hf⟩ := Channel.cmp64Imm32Step o a.atEnd.dest 0x49 0xfd 0x1fffff
    (by decide) rfl rfl bytes20b7f6
  have b : Keep r l root 0x20b7fd := keep a.atEnd.bank cmp
  have big : cc (stage r (l+1)) 7 = decide (¬(R r k 2).toNat < hugePageSize) := by
    change flags _ = cmpSpec (R r l 13) (0x1fffff : Word) at hf
    rw [cc,hf,a.len,Channel.cmpSpec_ja,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    change 0x1fffff < (R r k 2).toNat ↔ ¬(R r k 2).toNat < 0x200000
    omega
  by_cases small : (R r k 2).toNat < hugePageSize
  case neg =>
    rw [ite_eq_right (show ¬baseScan (R r k 2) (R r k 8) from fun t => small t.1)]
    have c : Keep r (l+1) root 0x20b8f0 := keep b.atEnd.bank
      (cond32 o b.atEnd.dest 7 0xed true (big.trans (decide_eq_true small)) bytes20b7fd (by decide))
    exact ⟨_,a.move c.atEnd (b.trail.trans c.trail) (fun j _ => (c.regs j).trans (b.regs j))⟩
  have c : Keep r (l+1) root 0x20b803 := keep b.atEnd.bank
    (cond32 o b.atEnd.dest 7 0xed false (big.trans (decide_eq_false (fun z => z small))) bytes20b7fd (by decide))
  obtain ⟨d,_,flag⟩ := modeFlag o c.atEnd bytes20b803 ((c.regs 12).trans ((b.regs 12).trans a.mode))
  have e : Keep r (l+3) root (if baseScan (R r k 2) (R r k 8) then 0x20b80c else 0x20b8f0) := by
    by_cases fixed : mapFixed (R r k 8)
    · rw [ite_eq_right (show ¬baseScan (R r k 2) (R r k 8) from fun z => z.2 fixed)]
      exact keep d.atEnd.bank (cond32 o d.atEnd.dest 5 0xe4 true
        (flag.trans (decide_eq_true fixed)) bytes20b806 (by decide))
    · rw [ite_eq_left (show baseScan (R r k 2) (R r k 8) from ⟨small,fixed⟩)]
      exact keep d.atEnd.bank (cond32 o d.atEnd.dest 5 0xe4 false
        (flag.trans (decide_eq_false fixed)) bytes20b806 (by decide))
  exact ⟨_,a.move e.atEnd (((b.trail.trans c.trail).trans d.trail).trans e.trail)
    (fun j _ => by rw [e.regs,d.regs,c.regs,b.regs])⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
