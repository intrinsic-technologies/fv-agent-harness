import Harness.Proofs.VmSearch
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

variable {u j : Nat}

theorem foundInit (o : Ordinary r) (found : Found r k l root slot sp ret i n) (pos : 0 < n) :
    Walk r k (l+9) root 0x20b8b0 (localStack sp) ∧ ScanFrame r k (l+9) slot sp ret ∧
    R r (l+9) 13 + 4096 = vaAt i ∧ R r (l+9) 3 = vaAt (i+n-1) ∧ R r (l+9) 14 = vaAt i ∧
    (R r (l+9) 12).setWidth 8 = 0 := by
  have h := found.walk.atEnd
  have a : Put r l root 0x20b89a 1 (R r l 3 + 4096) :=
    put h.bank (Channel.lea64Step o h.dest 0x48 (by decide) 1 (.base 3 (.d32 4096))
      (by decide) rfl rfl bytes20b893)
  have b : Put r (l+1) root 0x20b89d 0 (R r (l+1) 1) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x48 0xc8 (by decide) rfl bytes20b89a)
  have c : Put r (l+2) root 0x20b8a0 0 (R r (l+2) 0 - R r (l+2) 15) :=
    (mmapSub o b.atEnd 0x4c 0xf8 (by decide) rfl bytes20b89d).1
  have endVA : R r (l+1) 1 = vaAt (i+n) := by
    rw [a.val,found.bx,vaStep,show i+n-1+1 = i+n by omega]
  have sub : vaAt (i+n) - num (4096*n) = vaAt i := by
    rw [←vaSum,BitVec.add_comm,BitVec.add_sub_cancel]
  have first : R r (l+3) 0 = vaAt i := by
    rw [c.val,b.val,endVA,b.other 15 (by decide),a.other 15 (by decide),found.size,sub]
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o c.atEnd.dest 0x48 0xc1 (by decide) rfl bytes20b8a0
  have d : Keep r (l+3) root 0x20b8a3 := keep c.atEnd.bank cmp
  have bd := found.fit.hi
  have flag : cc (stage r (l+4)) 6 = false := by
    change flags _ = cmpSpec (R r (l+3) 1) (R r (l+3) 0) at hf
    rw [cc,hf,c.other 1 (by decide),b.other 1 (by decide),endVA,first,
      belowOrEqual,vaNat _ (by omega),vaNat _ (by omega)]
    exact decide_eq_false (by omega)
  have e : Keep r (l+4) root 0x20b8a5 := keep d.atEnd.bank
    (cond8 o d.atEnd.dest 6 0x36 false flag bytes20b8a3 (by decide))
  have g : Put r (l+5) root 0x20b8a8 14 (R r (l+5) 0) :=
    put e.atEnd.bank (Channel.mov64RRStep o e.atEnd.dest 0x49 0xc6 (by decide) rfl bytes20b8a5)
  have x : Put r (l+6) root 0x20b8ab 13 (R r (l+6) 3) :=
    put g.atEnd.bank (Channel.mov64RRStep o g.atEnd.dest 0x49 0xdd (by decide) rfl bytes20b8a8)
  have y : Put r (l+7) root 0x20b8ae 13 (R r (l+7) 13 - R r (l+7) 15) :=
    (mmapSub o x.atEnd 0x4d 0xfd (by decide) rfl bytes20b8ab).1
  have z : Keep r (l+8) root 0x20b8b0 := keep y.atEnd.bank (Transfer.alignBytes o y.atEnd.dest bytes20b8ae)
  have pre := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  have tr := pre.trans (((g.trail.trans x.trail).trans y.trail).trans z.trail)
  have mid (j : BitVec 5) (a1 : j ≠ 1) (a0 : j ≠ 0) (a14 : j ≠ 14) : R r (l+6) j = R r l j := by
    rw [g.other j a14,e.regs,d.regs,c.other j a0,b.other j a0,a.other j a1]
  have eq (j : BitVec 5) (a1 : j ≠ 1) (a0 : j ≠ 0) (a14 : j ≠ 14) (a13 : j ≠ 13) :
      R r (l+9) j = R r l j := by rw [z.regs,y.other j a13,x.other j a13,mid j a1 a0 a14]
  refine ⟨⟨z.atEnd,found.walk.trail.after tr⟩,
    found.frame.move tr (eq 4 (by decide) (by decide) (by decide) (by decide))
      (eq 5 (by decide) (by decide) (by decide) (by decide)),?_,
    (eq 3 (by decide) (by decide) (by decide) (by decide)).trans found.bx,?_,?_⟩
  · rw [z.regs,y.val,x.val,mid 3 (by decide) (by decide) (by decide),found.bx,x.other 15 (by decide),
      mid 15 (by decide) (by decide) (by decide),found.size,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      BitVec.add_comm _ (4096:Word),←BitVec.add_assoc,vaStep,show i+n-1+1 = i+n by omega,
      ←BitVec.sub_eq_add_neg,sub]
  · rw [z.regs,y.other 14 (by decide),x.other 14 (by decide),g.val,e.regs,d.regs,first]
  · rw [eq 12 (by decide) (by decide) (by decide) (by decide),found.tag]

end VmClock
end JobChannel.HTTPS.Agent.Low
