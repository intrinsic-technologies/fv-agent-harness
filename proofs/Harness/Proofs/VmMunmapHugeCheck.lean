import Harness.Proofs.VmMunmapCheck
import Harness.Proofs.VmHugeRange
import X86Proofs.Instructions.And.Generated.Imm32.Triple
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

theorem anonInvalid (o : Ordinary r) (h : Here r k root p)
    (part : Slice p [0x48,0xc7,0xc0,0xea,0xff,0xff,0xff]) :
    Put r k root (p+7) 0 invalid ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h.dest (p+7)
    (mov_r64_imm32_effect_step p 0x48 0xc0 (by decide) rfl rfl 0xffffffea)
    (mov_r64_imm32_effect_exact p 0x48 0xc0 (by decide) rfl rfl 0xffffffea)
    h.dest.pc part rfl rfl
  refine ⟨put h.bank (Fetched.change step o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

theorem anonLE (x y : Word) : condHolds 6 (cmpSpec x y) = decide (x.toNat ≤ y.toNat) := by
  have z := Channel.cmpSpec_ja x y
  rw [condHolds_7,←condHolds_6] at z
  have a := congrArg Bool.not z
  simp only [Bool.not_not] at a
  rw [a,Bool.eq_iff_iff]; simp

theorem munAlign (o : Ordinary r) (h : Here r k root 0x20baf4) :
    Put r k root 0x20bafa 2 (((R r k 2).setWidth 32 &&& 0x1fffff).setWidth 64) ∧
    cc (stage r (k+1)) 4 = decide (((R r k 2).setWidth 32 &&& 0x1fffff) = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x20bafa
    (and_r32_imm32_effect_step 0x20baf4 0xe2 0x1fffff rfl rfl)
    (and_r32_imm32_effect_exact 0x20baf4 0xe2 0x1fffff rfl rfl)
    h.dest.pc bytes20baf4 rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl
  · rw [cc,(Fetched.result edge o).next o]
    exact Channel.testFlags_zf (v := ((R r k 2).setWidth 32 &&& 0x1fffff)) e.flags

structure MunRejected (r : KernelRun) (k l : Nat) (root : Word) : Prop
    extends Walk r k l root 0x20bb31 noWrite where
  ptr : R r l 4 = R r k 4
  ax : R r l 0 = invalid

theorem munAligned (o : Ordinary r) (h : Here r k root 0x20badc) :
    ((R r k 15).toNat ≥ hugeVaBase ∧ (R r k 15).toNat % hugePageSize = 0 ∧
      Walk r k (k+9) root 0x20bafc noWrite ∧ R r (k+9) 6 = R r k 15 ∧
      R r (k+9) 0 = invalid ∧ R r (k+9) 1 = R r k 0 ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → R r (k+9) j = R r k j) ∨
    (( (R r k 15).toNat < hugeVaBase ∨ (R r k 15).toNat % hugePageSize ≠ 0) ∧
      ∃ l, MunRejected r k l root) := by
  have a : Put r k root 0x20badf 1 (R r k 0) := put h.bank
    (Channel.mov64RRStep o h.dest 0x48 0xc1 (by decide) rfl bytes20badc)
  have b : Put r (k+1) root 0x20bae2 0 (R r (k+1) 15) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x4c 0xf8 (by decide) rfl bytes20badf)
  obtain ⟨sh,neq⟩ := Trap.shr64Imm8Step o b.atEnd.dest 0x48 0xe8 33 (by decide) rfl rfl bytes20bae2
  have c : Put r (k+2) root 0x20bae6 0 (R r (k+2) 0 >>> 33) := put b.atEnd.bank sh
  obtain ⟨d,fc⟩ := anonInvalid o c.atEnd bytes20bae6
  have fl : cc (stage r (k+4)) 4 = decide ((R r k 15).toNat < hugeVaBase) := by
    have hn : cc (stage r (k+3)) 5 = !((R r (k+2) 0 >>> 33) == 0) := neq (by decide)
    rw [neBit,b.val,a.other 15 (by decide)] at hn
    have e := congrArg Bool.not hn
    simp only [Bool.not_not] at e
    rw [cc,fc,←cc]
    change Z r (k+3) = _
    rw [e,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,hugeBaseTest]
  have t := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have rd (j : BitVec 5) (x : j ≠ 0) (y : j ≠ 1) : R r (k+4) j = R r k j := by
    rw [d.other j x,c.other j x,b.other j x,a.other j y]
  by_cases small : (R r k 15).toNat < hugeVaBase
  · have e : Keep r (k+4) root 0x20bb31 := keep d.atEnd.bank
      (cond8 o d.atEnd.dest 4 0x42 true (fl.trans (decide_eq_true small)) bytes20baed (by decide))
    exact .inr ⟨.inl small,_,⟨⟨e.atEnd,t.trans e.trail⟩,(e.regs 4).trans (rd 4 (by decide) (by decide)),
      (e.regs 0).trans d.val⟩⟩
  have e : Keep r (k+4) root 0x20baef := keep d.atEnd.bank
    (cond8 o d.atEnd.dest 4 0x42 false (fl.trans (decide_eq_false small)) bytes20baed (by decide))
  have f : Put r (k+5) root 0x20baf2 6 (R r (k+5) 15) := put e.atEnd.bank
    (Channel.mov64RRStep o e.atEnd.dest 0x4c 0xfe (by decide) rfl bytes20baef)
  have g : Put r (k+6) root 0x20baf4 2 (((R r (k+6) 6).setWidth 32).setWidth 64) := put f.atEnd.bank
    (Channel.mov32RRStep o f.atEnd.dest 0xf2 rfl bytes20baf2)
  obtain ⟨u,hz⟩ := munAlign o g.atEnd
  have si := f.val.trans ((e.regs 15).trans (rd 15 (by decide) (by decide)))
  have fl' : cc (stage r (k+8)) 5 = !decide ((R r k 15).toNat % hugePageSize = 0) := by
    rw [neBit,Z,hz,g.val,si]
    apply congrArg Bool.not
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,hugeLowBits]
  have mid := (((t.trans e.trail).trans f.trail).trans g.trail).trans u.trail
  have ru (j : BitVec 5) (x : j ≠ 2) (y : j ≠ 6) : R r (k+8) j = R r (k+4) j := by
    rw [u.other j x,g.other j x,f.other j y,e.regs]
  by_cases align : (R r k 15).toNat % hugePageSize = 0
  case neg =>
    have v : Keep r (k+8) root 0x20bb31 := keep u.atEnd.bank
      (cond8 o u.atEnd.dest 5 0x35 true (by rw [fl',decide_eq_false align]; rfl) bytes20bafa (by decide))
    exact .inr ⟨.inr align,_,⟨⟨v.atEnd,mid.trans v.trail⟩,
      by rw [v.regs,ru 4 (by decide) (by decide),rd 4 (by decide) (by decide)],
      by rw [v.regs,ru 0 (by decide) (by decide),d.val]⟩⟩
  have v : Keep r (k+8) root 0x20bafc := keep u.atEnd.bank
    (cond8 o u.atEnd.dest 5 0x35 false (by rw [fl',decide_eq_true align]; rfl) bytes20bafa (by decide))
  refine .inl ⟨Nat.le_of_not_gt small,align,⟨v.atEnd,mid.trans v.trail⟩,?_,?_,?_,?_⟩
  · rw [v.regs,u.other 6 (by decide),g.other 6 (by decide),si]
  · rw [v.regs,ru 0 (by decide) (by decide),d.val]
  · rw [v.regs,ru 1 (by decide) (by decide),d.other 1 (by decide),c.other 1 (by decide),
      b.other 1 (by decide),a.val]
  · intro j x y z w
    rw [v.regs,ru j z w,rd j x y]

theorem munHugeCheck (o : Ordinary r) (h : Here r k root 0x20badc)
    (cap : R r k 0 = num (hugeBytes slot)) :
    (hugeRange slot (R r k 15) (R r k 14) ∧ Walk r k (k+16) root 0x20bb16 noWrite ∧
      R r (k+16) 6 = R r k 15 ∧ R r (k+16) 14 = R r k 14 ∧
      R r (k+16) 4 = R r k 4 ∧ R r (k+16) 3 = R r k 3) ∨
    (¬hugeRange slot (R r k 15) (R r k 14) ∧ ∃ l, MunRejected r k l root) := by
  rcases munAligned o h with ⟨lo,align,start,si,ax,cx,regs⟩|⟨bad,exit⟩
  case inr =>
    exact .inr ⟨fun ok => bad.elim (Nat.not_lt_of_ge ok.1) (· ok.2.1),exit⟩
  have a : Put r (k+9) root 0x20bb06 2 0x200000000 := put start.atEnd.bank
    (Dispatch.mov64Imm64Step o start.atEnd.dest 0x48 0xba (by decide) (by unfold MovImmOpcode; decide)
      0x200000000 bytes20bafc)
  have b : Put r (k+10) root 0x20bb09 1 (R r (k+10) 1 + R r (k+10) 2) := put a.atEnd.bank
    (hugeAdd o a.atEnd.dest 0x48 0xd1 (by decide) rfl bytes20bb06)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o b.atEnd.dest 0x48 0xf1 (by decide) rfl bytes20bb09
  have c : Keep r (k+11) root 0x20bb0c := keep b.atEnd.bank cmp
  have endNat : (R r (k+12) 1).toNat = hugeVaBase + hugeBytes slot := by
    rw [c.regs,b.val,a.other 1 (by decide),cx,cap,a.val]
    exact hugeEndNat slot
  have rc (j : BitVec 5) (x : j ≠ 1) (y : j ≠ 2) : R r (k+12) j = R r (k+9) j := by
    rw [c.regs,b.other j x,a.other j y]
  have rs := (rc 6 (by decide) (by decide)).trans si
  have over : cc (stage r (k+12)) 6 = decide (hugeVaBase + hugeBytes slot ≤ (R r k 15).toNat) := by
    change flags _ = cmpSpec (R r (k+11) 1) (R r (k+11) 6) at hf
    rw [cc,hf,anonLE,←c.regs 1,←c.regs 6,endNat,rs]
  have t := ((start.trail.trans a.trail).trans b.trail).trans c.trail
  have ps := (rc 4 (by decide) (by decide)).trans (regs 4 (by decide) (by decide) (by decide) (by decide))
  have err := (rc 0 (by decide) (by decide)).trans ax
  by_cases above : hugeVaBase + hugeBytes slot ≤ (R r k 15).toNat
  · have d : Keep r (k+12) root 0x20bb31 := keep c.atEnd.bank
      (cond8 o c.atEnd.dest 6 0x23 true (over.trans (decide_eq_true above)) bytes20bb0c (by decide))
    exact .inr ⟨fun ok => Nat.not_lt_of_ge above ok.2.2.1,_,
      ⟨⟨d.atEnd,t.trans d.trail⟩,(d.regs 4).trans ps,(d.regs 0).trans err⟩⟩
  have d : Keep r (k+12) root 0x20bb0e := keep c.atEnd.bank
    (cond8 o c.atEnd.dest 6 0x23 false (over.trans (decide_eq_false above)) bytes20bb0c (by decide))
  have e : Put r (k+13) root 0x20bb11 1 (R r (k+13) 1 - R r (k+13) 6) := put d.atEnd.bank
    (anonSub o d.atEnd.dest 0x48 0xf1 (by decide) rfl bytes20bb0e).1
  obtain ⟨cmp',hf'⟩ := Channel.cmp64RRStep o e.atEnd.dest 0x4c 0xf1 (by decide) rfl bytes20bb11
  have f : Keep r (k+14) root 0x20bb14 := keep e.atEnd.bank cmp'
  have sz := (rc 14 (by decide) (by decide)).trans (regs 14 (by decide) (by decide) (by decide) (by decide))
  have over' : cc (stage r (k+15)) 2 =
      decide (hugeVaBase + hugeBytes slot < (R r k 15).toNat + (R r k 14).toNat) := by
    change flags _ = cmpSpec (R r (k+14) 1) (R r (k+14) 14) at hf'
    rw [cc,hf',condHolds_2,Refine.cmpSpec_CF,e.val,e.other 14 (by decide),d.regs,d.regs,d.regs,
      rs,sz,BitVec.toNat_sub,endNat,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    have bd := hugeBound slot
    unfold hugeVaBase at *
    omega
  have mid := ((t.trans d.trail).trans e.trail).trans f.trail
  have rf (j : BitVec 5) (x : j ≠ 1) : R r (k+15) j = R r (k+12) j := by
    rw [f.regs,e.other j x,d.regs]
  by_cases too : hugeVaBase + hugeBytes slot < (R r k 15).toNat + (R r k 14).toNat
  · have g : Keep r (k+15) root 0x20bb31 := keep f.atEnd.bank
      (cond8 o f.atEnd.dest 2 0x1b true (over'.trans (decide_eq_true too)) bytes20bb14 (by decide))
    exact .inr ⟨fun ok => Nat.not_lt_of_ge ok.2.2.2 too,_,
      ⟨⟨g.atEnd,mid.trans g.trail⟩,by rw [g.regs,rf 4 (by decide),ps],by rw [g.regs,rf 0 (by decide),err]⟩⟩
  have g : Keep r (k+15) root 0x20bb16 := keep f.atEnd.bank
    (cond8 o f.atEnd.dest 2 0x1b false (over'.trans (decide_eq_false too)) bytes20bb14 (by decide))
  exact .inl ⟨⟨lo,align,Nat.lt_of_not_ge above,Nat.le_of_not_gt too⟩,⟨g.atEnd,mid.trans g.trail⟩,
    by rw [g.regs,rf 6 (by decide),rs],by rw [g.regs,rf 14 (by decide),sz],
    by rw [g.regs,rf 4 (by decide),ps],
    by rw [g.regs,rf 3 (by decide),rc 3 (by decide) (by decide),
      regs 3 (by decide) (by decide) (by decide) (by decide)]⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
