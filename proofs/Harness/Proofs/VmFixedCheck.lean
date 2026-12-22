import Harness.Proofs.VmMmapBranch
import Harness.Proofs.VmMunmap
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

def fixedOk (v : Word) (n : Nat) :=
  v.toNat % 4096 = 0 ∧ 0x102000000 ≤ v.toNat ∧ v.toNat + 4096*n ≤ 0x103ef0000
instance (v : Word) (n : Nat) : Decidable (fixedOk v n) := by unfold fixedOk; infer_instance

def fixedError (v : Word) : Word := if v.toNat % 4096 = 0 then noMemory else invalid

theorem fixedBounds {v : Word} (ok : fixedOk v n) :
    v = vaAt (unmapIndex v) ∧ 8192 ≤ unmapIndex v ∧ unmapIndex v + n ≤ 16112 := by
  unfold fixedOk at ok
  unfold unmapIndex
  refine ⟨?_,by omega,by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [vaNat _ (by omega)]
  omega

theorem fixedRange (v : Word) :
    (0xfffffffefc110000 + v).toNat < 0xfffffffffe110000 ↔
      ¬(0x102000000 ≤ v.toNat ∧ v.toNat < 0x103ef0000) := by
  rw [BitVec.toNat_add]
  change (0xfffffffefc110000 + v.toNat) % 2^64 < _ ↔ _
  omega

theorem fixedRounded {v len : Word} (al : v.toNat % 4096 = 0) (nz : len ≠ 0)
    (ok : 0x102000000 ≤ v.toNat ∧ v.toNat < 0x103ef0000) :
    fixedOk v (unmapPages len) ↔ v.toNat + len.toNat ≤ 0x103ef0000 := by
  have pos : len.toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
  unfold fixedOk unmapPages
  omega

theorem fixedStart (o : Ordinary r) (a : AnonArgs r k l root 0x20b744 slot sp ret)
    (low : ret.toNat < 2^32) (nz : R r k 2 ≠ 0) :
    (¬fixedOk (R r k 6) (unmapPages (R r k 2)) ∧
      ∃ m, Returned r k m root ret sp (fixedError (R r k 6)) (localStack sp)) ∨
    ((R r k 6).toNat % 4096 = 0 ∧
      (0x102000000 ≤ (R r k 6).toNat ∧ (R r k 6).toNat < 0x103ef0000) ∧
      AnonArgs r k (l+9) root 0x20b779 slot sp ret ∧ R r (l+9) 0 = noMemory) := by
  have b : Put r l root 0x20b747 0 (R r l 14) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x4c 0xf0 (by decide) rfl bytes20b744)
  obtain ⟨sh,hf⟩ := shl64Imm8Step o b.atEnd.dest 0x48 0xe0 52 (by decide) rfl rfl bytes20b747
  have c : Put r (l+1) root 0x20b74b 0 (R r (l+1) 0 <<< 52) := put b.atEnd.bank sh
  obtain ⟨d,flag⟩ := alignError o c.atEnd bytes20b74b
  have f : cc (stage r (l+3)) 5 = !(decide ((R r k 6).toNat % 4096 = 0)) := by
    have eq : cc (stage r (l+2)) 5 = !((R r (l+1) 0 <<< 52) == 0) := hf (by decide)
    rw [flag,eq,b.val,a.addr,shiftAligned]
  have tr := (b.trail.trans c.trail).trans d.trail
  have eq (j : BitVec 5) (x : j ≠ 0) : R r (l+3) j = R r l j := by
    rw [d.other j x,c.other j x,b.other j x]
  by_cases al : (R r k 6).toNat % 4096 = 0
  case neg =>
    have e : Keep r (l+3) root 0x20ba75 := keep d.atEnd.bank
      (cond32 o d.atEnd.dest 5 0x31d true (by rw [f,decide_eq_false al]; rfl) bytes20b752 (by decide))
    have mid := tr.trans e.trail
    refine .inl ⟨fun ok => al ok.1,_,mmapReturn o e.atEnd (a.trail.after mid)
      (by rw [e.regs,eq 4 (by decide),a.ptr]) (a.words.above (Above.plain mid.below)) low ?_⟩
    rw [e.regs,d.val,fixedError,ite_eq_right al]
  have e : Keep r (l+3) root 0x20b758 := keep d.atEnd.bank
    (cond32 o d.atEnd.dest 5 0x31d false (by rw [f,decide_eq_true al]; rfl) bytes20b752 (by decide))
  have g : Put r (l+4) root 0x20b762 1 0xfffffffefc110000 := put e.atEnd.bank
    (Dispatch.mov64Imm64Step o e.atEnd.dest 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide)
      0xfffffffefc110000 bytes20b758)
  have u : Put r (l+5) root 0x20b765 1 (R r (l+5) 1 + R r (l+5) 14) :=
    put g.atEnd.bank (hugeAdd o g.atEnd.dest 0x4c 0xf1 (by decide) rfl bytes20b762)
  have v : Put r (l+6) root 0x20b76c 0 noMemory := put u.atEnd.bank
    (Trap.mov64Imm32Step o u.atEnd.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff4 bytes20b765)
  obtain ⟨cmp,flags1⟩ := Channel.cmp64Imm32Step o v.atEnd.dest 0x48 0xf9 0xfe110000
    (by decide) rfl rfl bytes20b76c
  have x : Keep r (l+7) root 0x20b773 := keep v.atEnd.bank cmp
  have below : cc (stage r (l+8)) 2 =
      decide (¬(0x102000000 ≤ (R r k 6).toNat ∧ (R r k 6).toNat < 0x103ef0000)) := by
    change flags _ = cmpSpec (R r (l+7) 1) (0xfffffffffe110000 : Word) at flags1
    rw [cc,flags1,condHolds_2,Refine.cmpSpec_CF,v.other 1 (by decide),u.val,g.val,
      g.other 14 (by decide),e.regs,eq 14 (by decide),a.addr,Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq]
    exact fixedRange _
  have pre := ((((tr.trans e.trail).trans g.trail).trans u.trail).trans v.trail).trans x.trail
  have regs (j : BitVec 5) (x0 : j ≠ 0) (x1 : j ≠ 1) : R r (l+8) j = R r l j := by
    rw [x.regs,v.other j x0,u.other j x1,g.other j x1,e.regs,eq j x0]
  by_cases inside : 0x102000000 ≤ (R r k 6).toNat ∧ (R r k 6).toNat < 0x103ef0000
  case neg =>
    have y : Keep r (l+8) root 0x20ba75 := keep x.atEnd.bank
      (cond32 o x.atEnd.dest 2 0x2fc true (below.trans (decide_eq_true inside)) bytes20b773 (by decide))
    have bad : ¬fixedOk (R r k 6) (unmapPages (R r k 2)) := by
      have pos : (R r k 2).toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
      unfold fixedOk unmapPages
      omega
    have mid := pre.trans y.trail
    refine .inl ⟨bad,_,mmapReturn o y.atEnd (a.trail.after mid)
      (by rw [y.regs,regs 4 (by decide) (by decide),a.ptr])
      (a.words.above (Above.plain mid.below)) low ?_⟩
    rw [y.regs,x.regs,v.val,fixedError,ite_eq_left al]
  have y : Keep r (l+8) root 0x20b779 := keep x.atEnd.bank
    (cond32 o x.atEnd.dest 2 0x2fc false (below.trans (decide_eq_false (fun z => z inside))) bytes20b773 (by decide))
  refine .inr ⟨al,inside,a.move y.atEnd (pre.trans y.trail) ?_,by rw [y.regs,x.regs,v.val]⟩
  intro j hj
  have x0 : j ≠ 0 := by intro h; subst j; exact absurd hj (by unfold callee; decide)
  have x1 : j ≠ 1 := by intro h; subst j; exact absurd hj (by unfold callee; decide)
  rw [y.regs,regs j x0 x1]

end VmClock
end JobChannel.HTTPS.Agent.Low
