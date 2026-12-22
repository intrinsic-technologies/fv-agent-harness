import Harness.Proofs.VmScanCount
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

variable {j c : Nat}

structure Found (r : KernelRun) (k l : Nat) (root : Word) (slot : Fin 16) (sp ret : Word)
    (i n : Nat) : Prop where
  fit : FirstFit (M r k) slot i n
  walk : Walk r k l root 0x20b893 (localStack sp)
  frame : ScanFrame r k l slot sp ret
  bx : R r l 3 = vaAt (i+n-1)
  size : R r l 15 = num (4096*n)
  tag : (R r l 12).setWidth 8 = 0

structure ScanRegs (r : KernelRun) (k l : Nat) (slot : Fin 16) (sp ret : Word) (j n c : Nat) : Prop
    extends ScanFrame r k l slot sp ret where
  bx : R r l 3 = vaAt j
  count : R r l 13 = num (4096*c)
  limit : R r l 14 = 0x103eeefff
  size : R r l 15 = num (4096*n)

theorem scanAdvance (o : Ordinary r) (h : Here r l root 0x20b860)
    (tr : Trail r k l (localStack sp)) (s : ScanRegs r k l slot sp ret j n c)
    (hi : j < 16112) (mode : ¬mapFixed (R r k 8)) :
    (j+1 = 16112 ∧ AnonArgs r k (l+9) root 0x20b8f0 slot sp ret) ∨
    (j+1 < 16112 ∧ Walk r k (l+4) root 0x20b870 (localStack sp) ∧
      ScanRegs r k (l+4) slot sp ret (j+1) n c ∧ (R r (l+4) 12).setWidth 8 = 0) := by
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o h.dest 0x4c 0xf3 (by decide) rfl bytes20b860
  have a : Keep r l root 0x20b863 := keep h.bank cmp
  have doneFlag : cc (stage r (l+1)) 7 = decide (j+1 = 16112) := by
    change flags _ = cmpSpec (R r l 3) (R r l 14) at hf
    rw [cc,hf,s.bx,s.limit,Channel.cmpSpec_ja,vaNat _ (by omega),Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq]
    change 0x103eeefff < _ ↔ _
    omega
  obtain ⟨b,bf⟩ := scanLimitTag o a.atEnd _ doneFlag
  have tag : (R r (l+2) 12).setWidth 8 = if decide (j+1 = 16112) then 1 else 0 := by
    rw [b.val,lowByte]; rfl
  have flag : cc (stage r (l+2)) 7 = decide (j+1 = 16112) := by rw [cc,bf,←cc,doneFlag]
  have mid := a.trail.trans b.trail
  by_cases stop : j+1 = 16112
  · have d : Keep r (l+2) root 0x20b8d2 := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 7 0x69 true (flag.trans (decide_eq_true stop)) bytes20b867 (by decide))
    have e : Keep r (l+3) root 0x20b8db := keep d.atEnd.bank (jump8 o d.atEnd.dest 7 bytes20b8d2 (by decide))
    have pre := (mid.trans d.trail).trans e.trail
    have f := s.toScanFrame.move pre (by rw [e.regs,d.regs,b.other 4 (by decide),a.regs])
      (by rw [e.regs,d.regs,b.other 5 (by decide),a.regs])
    obtain ⟨w,fr,_,zero,len,addr⟩ := scanRestore o e.atEnd f
    have nz : (R r (l+4) 12).setWidth 8 ≠ 0 := by rw [e.regs,d.regs,tag,decide_eq_true stop]; decide
    rw [ite_eq_right nz] at w
    exact .inl ⟨stop,⟨w.atEnd,tr.after (pre.trans w.trail)⟩,fr,
      by rw [fixedArg,ite_eq_right mode,zero],len,addr⟩
  have d : Keep r (l+2) root 0x20b869 := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 7 0x69 false (flag.trans (decide_eq_false stop)) bytes20b867 (by decide))
  have e : Put r (l+3) root 0x20b870 3 (R r (l+3) 3 + 4096) := put d.atEnd.bank
    (hugeAddImm o d.atEnd.dest 0x48 0xc3 4096 (by decide) rfl rfl bytes20b869)
  have pre := (mid.trans d.trail).trans e.trail
  have eq (x : BitVec 5) (ne : x ≠ 3) (ne' : x ≠ 12) : R r (l+4) x = R r l x := by
    rw [e.other x ne,d.regs,b.other x ne',a.regs]
  exact .inr ⟨by omega,⟨e.atEnd,tr.after pre⟩,⟨s.toScanFrame.move pre
    (eq 4 (by decide) (by decide)) (eq 5 (by decide) (by decide)),
    by rw [e.val,d.regs,b.other 3 (by decide),a.regs,s.bx,vaStep],
    (eq 13 (by decide) (by decide)).trans s.count,(eq 14 (by decide) (by decide)).trans s.limit,
    (eq 15 (by decide) (by decide)).trans s.size⟩,
    by rw [e.other 12 (by decide),d.regs,tag,decide_eq_false stop]; rfl⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
