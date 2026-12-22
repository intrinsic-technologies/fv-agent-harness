import Harness.Proofs.VmFixedCheck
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

theorem fixedLength {v : Word} (inside : 0x102000000 ≤ v.toNat ∧ v.toNat < 0x103ef0000) :
    (0x102000000 - v + 0x1ef0000).toNat = 0x103ef0000 - v.toNat := by
  rw [BitVec.toNat_add,BitVec.toNat_sub]
  rw [show (0x102000000 : Word).toNat = 0x102000000 from rfl,show (0x1ef0000 : Word).toNat = 0x1ef0000 from rfl]
  omega

theorem fixedCheck (o : Ordinary r) (a : AnonArgs r k l root 0x20b779 slot sp ret)
    (low : ret.toNat < 2^32) (nz : R r k 2 ≠ 0) (al : (R r k 6).toNat % 4096 = 0)
    (inside : 0x102000000 ≤ (R r k 6).toNat ∧ (R r k 6).toNat < 0x103ef0000)
    (ax : R r l 0 = noMemory) :
    (¬fixedOk (R r k 6) (unmapPages (R r k 2)) ∧
      ∃ m, Returned r k m root ret sp (fixedError (R r k 6)) (localStack sp)) ∨
    (fixedOk (R r k 6) (unmapPages (R r k 2)) ∧
      Walk r k (l+7) root 0x20b7a4 (localStack sp) ∧ MmapFrame r k (l+7) slot sp ret ∧
      R r (l+7) 14 = R r k 6 ∧ R r (l+7) 13 = num (4096 * unmapPages (R r k 2)) ∧
      0 < unmapPages (R r k 2)) := by
  have b : Put r l root 0x20b783 1 0x102000000 := put a.atEnd.bank
    (Dispatch.mov64Imm64Step o a.atEnd.dest 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide)
      0x102000000 bytes20b779)
  have c : Put r (l+1) root 0x20b786 1 (R r (l+1) 1 - R r (l+1) 14) :=
    (mmapSub o b.atEnd 0x4c 0xf1 (by decide) rfl bytes20b783).1
  have d : Put r (l+2) root 0x20b78d 1 (R r (l+2) 1 + 0x1ef0000) :=
    put c.atEnd.bank (hugeAddImm o c.atEnd.dest 0x48 0xc1 0x1ef0000 (by decide) rfl rfl bytes20b786)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o d.atEnd.dest 0x4c 0xe9 (by decide) rfl bytes20b78d
  have e : Keep r (l+3) root 0x20b790 := keep d.atEnd.bank cmp
  have flag : cc (stage r (l+4)) 2 = decide (¬fixedOk (R r k 6) (unmapPages (R r k 2))) := by
    change flags _ = cmpSpec (R r (l+3) 1) (R r (l+3) 13) at hf
    rw [cc,hf,condHolds_2,Refine.cmpSpec_CF,d.val,c.val,b.val,b.other 14 (by decide),a.addr,
      fixedLength inside,d.other 13 (by decide),c.other 13 (by decide),b.other 13 (by decide),a.len,
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,fixedRounded al nz inside]
    omega
  have tr := ((b.trail.trans c.trail).trans d.trail).trans e.trail
  have eq (j : BitVec 5) (x : j ≠ 1) : R r (l+4) j = R r l j := by
    rw [e.regs,d.other j x,c.other j x,b.other j x]
  by_cases ok : fixedOk (R r k 6) (unmapPages (R r k 2))
  case neg =>
    have f : Keep r (l+4) root 0x20ba75 := keep e.atEnd.bank
      (cond32 o e.atEnd.dest 2 0x2df true (flag.trans (decide_eq_true ok)) bytes20b790 (by decide))
    have mid := tr.trans f.trail
    refine .inl ⟨ok,_,mmapReturn o f.atEnd (a.trail.after mid)
      (by rw [f.regs,eq 4 (by decide),a.ptr]) (a.words.above (Above.plain mid.below)) low ?_⟩
    rw [f.regs,eq 0 (by decide),ax,fixedError,ite_eq_left al]
  have f : Keep r (l+4) root 0x20b796 := keep e.atEnd.bank
    (cond32 o e.atEnd.dest 2 0x2df false (flag.trans (decide_eq_false (fun z => z ok))) bytes20b790 (by decide))
  have g : Put r (l+5) root 0x20b79d 13 (R r (l+5) 13 + 4095) := put f.atEnd.bank
    (hugeAddImm o f.atEnd.dest 0x49 0xc5 4095 (by decide) rfl rfl bytes20b796)
  have u : Put r (l+6) root 0x20b7a4 13 (R r (l+6) 13 &&& 0xfffffffffffff000) :=
    put g.atEnd.bank (Trap.and64Imm32Step o g.atEnd.dest 0x49 0xe5 0xfffff000
      (by decide) rfl rfl bytes20b79d)
  have mid := ((tr.trans f.trail).trans g.trail).trans u.trail
  have regs (j : BitVec 5) (x : j ≠ 1) (y : j ≠ 13) : R r (l+7) j = R r l j := by
    rw [u.other j y,g.other j y,f.regs,eq j x]
  have lim := (fixedRounded al nz inside).mp ok
  obtain ⟨_,rounded,_,pos⟩ := roundRange (v := R r k 6) (len := R r k 2)
    ⟨al,nz,by unfold inWindow; omega,by omega⟩
  refine .inr ⟨ok,⟨u.atEnd,a.trail.after mid⟩,
    a.toMmapFrame.move mid (regs 4 (by decide) (by decide)) (regs 5 (by decide) (by decide)),
    (regs 14 (by decide) (by decide)).trans a.addr,?_,pos⟩
  rw [u.val,g.val,f.regs,eq 13 (by decide),a.len,rounded]

end VmClock
end JobChannel.HTTPS.Agent.Low
