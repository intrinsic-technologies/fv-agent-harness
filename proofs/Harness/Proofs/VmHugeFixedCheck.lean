import Harness.Proofs.VmMmapCapacity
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

def hugeFixedError (v : Word) : Word := if v.toNat % hugePageSize = 0 then noMemory else invalid

theorem hugeFixedCheck (o : Ordinary r) (a : AnonArgs r k l root 0x20b910 slot sp ret)
    (low : ret.toNat < 2^32) (nz : R r k 2 ≠ 0) (lo : hugeVaBase ≤ (R r k 6).toNat)
    (endVA : R r l 15 = num (hugeBytes slot) + 0x200000000) :
    (¬hugeRange slot (R r k 6) (R r k 2) ∧
      ∃ m, Returned r k m root ret sp (hugeFixedError (R r k 6)) (localStack sp)) ∨
    (hugeRange slot (R r k 6) (R r k 2) ∧
      Walk r k (l+11) root 0x20b94b (localStack sp) ∧ MmapFrame r k (l+11) slot sp ret ∧
      R r (l+11) 14 = hugeVaAt (hugeIndex (R r k 6)) ∧
      R r (l+11) 13 = num (0x200000 * hugeCount (R r k 2)) ∧ 0 < hugeCount (R r k 2)) := by
  have b : Put r l root 0x20b913 0 (R r l 14) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x4c 0xf0 (by decide) rfl bytes20b910)
  obtain ⟨sh,hf⟩ := shl64Imm8Step o b.atEnd.dest 0x48 0xe0 43 (by decide) rfl rfl bytes20b913
  have c : Put r (l+1) root 0x20b917 0 (R r (l+1) 0 <<< 43) := put b.atEnd.bank sh
  obtain ⟨d,flag⟩ := alignError o c.atEnd bytes20b917
  have f : cc (stage r (l+3)) 5 = !(decide ((R r k 6).toNat % hugePageSize = 0)) := by
    have eq : cc (stage r (l+2)) 5 = !((R r (l+1) 0 <<< 43) == 0) := hf (by decide)
    rw [flag,eq,b.val,a.addr,hugeAligned]
  have tr := (b.trail.trans c.trail).trans d.trail
  have eq (j : BitVec 5) (x : j ≠ 0) : R r (l+3) j = R r l j := by
    rw [d.other j x,c.other j x,b.other j x]
  by_cases al : (R r k 6).toNat % hugePageSize = 0
  case neg =>
    have e : Keep r (l+3) root 0x20ba75 := keep d.atEnd.bank
      (cond32 o d.atEnd.dest 5 0x151 true (by rw [f,decide_eq_false al]; rfl) bytes20b91e (by decide))
    have mid := tr.trans e.trail
    refine .inl ⟨fun ok => al ok.2.1,_,mmapReturn o e.atEnd (a.trail.after mid)
      (by rw [e.regs,eq 4 (by decide),a.ptr]) (a.words.above (Above.plain mid.below)) low ?_⟩
    rw [e.regs,d.val,hugeFixedError,ite_eq_right al]
  have e : Keep r (l+3) root 0x20b924 := keep d.atEnd.bank
    (cond32 o d.atEnd.dest 5 0x151 false (by rw [f,decide_eq_true al]; rfl) bytes20b91e (by decide))
  have g : Put r (l+4) root 0x20b92b 0 noMemory := put e.atEnd.bank
    (Trap.mov64Imm32Step o e.atEnd.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff4 bytes20b924)
  obtain ⟨sub,hsub⟩ := mmapSub o g.atEnd 0x4d 0xf7 (by decide) rfl bytes20b92b
  have u : Put r (l+5) root 0x20b92e 15 (R r (l+5) 15 - R r (l+5) 14) := sub
  have off : (R r (l+5) 15).toNat = hugeVaBase + hugeBytes slot := by
    rw [g.other 15 (by decide),e.regs,eq 15 (by decide),endVA]
    exact hugeEndNat slot
  have addr : R r (l+5) 14 = R r k 6 := by
    rw [g.other 14 (by decide),e.regs,eq 14 (by decide),a.addr]
  have past : cc (stage r (l+6)) 6 = decide (hugeVaBase + hugeBytes slot ≤ (R r k 6).toNat) := by
    change flags _ = cmpSpec (R r (l+5) 15) (R r (l+5) 14) at hsub
    rw [cc,hsub,belowOrEqual,off,addr]
  have pre := ((tr.trans e.trail).trans g.trail).trans u.trail
  have regs (j : BitVec 5) (x : j ≠ 0) (y : j ≠ 15) : R r (l+6) j = R r l j := by
    rw [u.other j y,g.other j x,e.regs,eq j x]
  by_cases bad : hugeVaBase + hugeBytes slot ≤ (R r k 6).toNat
  · have v : Keep r (l+6) root 0x20ba75 := keep u.atEnd.bank
      (cond32 o u.atEnd.dest 6 0x141 true (past.trans (decide_eq_true bad)) bytes20b92e (by decide))
    have mid := pre.trans v.trail
    refine .inl ⟨fun ok => Nat.not_lt_of_ge bad ok.2.2.1,_,mmapReturn o v.atEnd (a.trail.after mid)
      (by rw [v.regs,regs 4 (by decide) (by decide),a.ptr])
      (a.words.above (Above.plain mid.below)) low ?_⟩
    rw [v.regs,u.other 0 (by decide),g.val,hugeFixedError,ite_eq_left al]
  have v : Keep r (l+6) root 0x20b934 := keep u.atEnd.bank
    (cond32 o u.atEnd.dest 6 0x141 false (past.trans (decide_eq_false bad)) bytes20b92e (by decide))
  obtain ⟨cmp,hcmp⟩ := Channel.cmp64RRStep o v.atEnd.dest 0x4d 0xef (by decide) rfl bytes20b934
  have x : Keep r (l+7) root 0x20b937 := keep v.atEnd.bank cmp
  have big : cc (stage r (l+8)) 2 =
      decide (hugeVaBase + hugeBytes slot < (R r k 6).toNat + (R r k 2).toNat) := by
    change flags _ = cmpSpec (R r (l+7) 15) (R r (l+7) 13) at hcmp
    rw [cc,hcmp,condHolds_2,Refine.cmpSpec_CF,v.regs 15,v.regs 13,u.val,
      regs 13 (by decide) (by decide),a.len,BitVec.toNat_sub,off,addr,Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq]
    have bound := hugeBound slot
    unfold hugeVaBase at *
    omega
  have more := (pre.trans v.trail).trans x.trail
  by_cases far : hugeVaBase + hugeBytes slot < (R r k 6).toNat + (R r k 2).toNat
  · have y : Keep r (l+8) root 0x20ba75 := keep x.atEnd.bank
      (cond32 o x.atEnd.dest 2 0x138 true (big.trans (decide_eq_true far)) bytes20b937 (by decide))
    have mid := more.trans y.trail
    refine .inl ⟨fun ok => Nat.not_lt_of_ge ok.2.2.2 far,_,mmapReturn o y.atEnd (a.trail.after mid)
      (by rw [y.regs,x.regs,v.regs,regs 4 (by decide) (by decide),a.ptr])
      (a.words.above (Above.plain mid.below)) low ?_⟩
    rw [y.regs,x.regs,v.regs,u.other 0 (by decide),g.val,hugeFixedError,ite_eq_left al]
  have y : Keep r (l+8) root 0x20b93d := keep x.atEnd.bank
    (cond32 o x.atEnd.dest 2 0x138 false (big.trans (decide_eq_false far)) bytes20b937 (by decide))
  have z : Put r (l+9) root 0x20b944 13 (R r (l+9) 13 + 0x1fffff) := put y.atEnd.bank
    (hugeAddImm o y.atEnd.dest 0x49 0xc5 0x1fffff (by decide) rfl rfl bytes20b93d)
  have t : Put r (l+10) root 0x20b94b 13 (R r (l+10) 13 &&& 0xffffffffffe00000) :=
    put z.atEnd.bank (Trap.and64Imm32Step o z.atEnd.dest 0x49 0xe5 0xffe00000
      (by decide) rfl rfl bytes20b944)
  have mid := ((more.trans y.trail).trans z.trail).trans t.trail
  have post (j : BitVec 5) (x0 : j ≠ 0) (x1 : j ≠ 13) (x2 : j ≠ 15) :
      R r (l+11) j = R r l j := by
    rw [t.other j x1,z.other j x1,y.regs,x.regs,v.regs,regs j x0 x2]
  have ok : hugeRange slot (R r k 6) (R r k 2) := ⟨lo,al,by omega,by omega⟩
  obtain ⟨va,rounded,_,pos⟩ := hugeRoundRange nz ok
  refine .inr ⟨ok,⟨t.atEnd,a.trail.after mid⟩,a.toMmapFrame.move mid
    (post 4 (by decide) (by decide) (by decide)) (post 5 (by decide) (by decide) (by decide)),
    (post 14 (by decide) (by decide) (by decide)).trans (a.addr.trans va),?_,pos⟩
  rw [t.val,z.val,y.regs,x.regs,v.regs,regs 13 (by decide) (by decide),a.len]
  exact rounded

end VmClock
end JobChannel.HTTPS.Agent.Low
