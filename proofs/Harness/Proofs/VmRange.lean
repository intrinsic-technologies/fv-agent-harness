import Harness.Proofs.VmSweep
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

theorem unmapFrame (o : Ordinary r) (h : Here r k root 0x205520)
    (ptr : R r k 4 = sp) (room : Room sp 16) (top : Contains (M r k) sp ret) :
    Walk r k (k+3) root 0x205525 (localStack sp) ∧ R r (k+3) 4 = down sp 16 ∧
    Words (M r (k+3)) (down sp 16) [R r k 3,R r k 5,ret] ∧
    ∀ j, j ≠ 4 → j ≠ 5 → R r (k+3) j = R r k j := by
  have bot := room.lo
  have w0 : Words (M r k) (R r k 4) [ret] := by rw [ptr]; exact ⟨top,True.intro⟩
  have p0 : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u : Pushed r k root 0x205521 (R r k 4 - 8) (R r k 5) :=
    push o h.dest rfl (by rw [p0]; exact room.push h.bank 8 (by decide))
      0x55 (by unfold PushOpcode; decide) bytes205520
  have a := pushed h.bank u
  have b : Put r (k+1) root 0x205524 5 (R r (k+1) 4) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xe5 (by decide) rfl bytes205521)
  have w1 := (u.words w0).survive ⟨Above.plain b.trail.below,b.other 4 (by decide)⟩
  have p1 : R r (k+2) 4 - 8 = down sp 16 := by
    rw [b.other 4 (by decide),a.ptr,p0]; exact downSub sp 8 8
  have v : Pushed r (k+2) root 0x205525 (R r (k+2) 4 - 8) (R r (k+2) 3) :=
    push o b.atEnd.dest rfl (by rw [p1]; exact room.push b.atEnd.bank 16 (by decide))
      0x53 (by unfold PushOpcode; decide) bytes205524
  have c := pushed b.atEnd.bank v
  have w2 := v.words w1
  have ps := c.ptr.trans p1
  rw [b.other 3 (by decide),a.other 3 (by decide)] at w2
  refine ⟨⟨c.atEnd,((a.trail.widen ?_).after b.trail).trans (c.trail.widen ?_)⟩,ps,?_,fun j x y => ?_⟩
  · unfold area localStack; rw [p0,room.downNat 8 (by decide)]; omega
  · unfold area localStack; rw [p1,room.downNat 16 (by decide)]; omega
  · rw [←ps]; exact w2
  · rw [c.other j x,b.other j y,a.other j x]

theorem alignVA (i : Nat) (hi : i ≤ 16384) : vaAt i &&& 0xfffffffffffff000 = vaAt i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,vaNat i hi,Transfer.maskNat _ _ 52 (by decide) (by decide)]
  omega

theorem vaSum (i n : Nat) : num (4096*n) + vaAt i = vaAt (i+n) := by
  unfold vaAt
  rw [Transfer.num_add]
  exact congrArg num (by omega)

theorem unmapLimits (o : Ordinary r) (h : Here r k root 0x205525)
    (si : R r k 6 = vaAt i) (dx : R r k 2 = num (4096*n)) (bd : i+n ≤ 16384) :
    Walk r k (k+13) root (if n = 0 then 0x2055ef else 0x205563) noWrite ∧
    R r (k+13) 0 = vaAt i ∧ R r (k+13) 1 = vaAt (i+n) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → R r (k+13) j = R r k j := by
  have a := op205525 o h
  have b : Put r (k+1) root 0x205532 0 0x100000000 := put a.atEnd.bank
    (Dispatch.mov64Imm64Step o a.atEnd.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0x100000000 bytes205528)
  obtain ⟨cmp1,h1⟩ := Channel.cmp64RRStep o b.atEnd.dest 0x48 0xc6 (by decide) rfl bytes205532
  have c : Keep r (k+2) root 0x205535 := keep b.atEnd.bank cmp1
  have d := op205535 o c.atEnd
  have lo := vaNat i (by omega)
  have hi := vaNat (i+n) bd
  have start : R r (k+4) 0 = vaAt i := by
    change flags _ = cmpSpec (R r (k+2) 6) (R r (k+2) 0) at h1
    rw [d.val,cc,h1,Channel.cmpSpec_ja,c.regs,c.regs,b.val,b.other 6 (by decide),a.other 6 (by decide),si]
    split
    · rfl
    · rename_i cond
      simp only [decide_eq_true_eq] at cond
      change ¬ 0x100000000 < _ at cond
      apply BitVec.eq_of_toNat_eq
      change 0x100000000 = _
      omega
  have e : Put r (k+4) root 0x205543 6 0x104000000 := put d.atEnd.bank
    (Dispatch.mov64Imm64Step o d.atEnd.dest 0x48 0xbe (by decide) (by unfold MovImmOpcode; decide)
      0x104000000 bytes205539)
  obtain ⟨cmp2,h2⟩ := Channel.cmp64RRStep o e.atEnd.dest 0x48 0xf2 (by decide) rfl bytes205543
  have f : Keep r (k+5) root 0x205546 := keep e.atEnd.bank cmp2
  obtain ⟨g,fg⟩ := op205546 o f.atEnd
  have t := op205549 o g.atEnd
  have sum : R r (k+5) 2 = vaAt (i+n) := by
    rw [e.other 2 (by decide),d.other 2 (by decide),c.regs,b.other 2 (by decide),a.val,si,dx,vaSum]
  have bound : R r (k+8) 1 = vaAt (i+n) := by
    change flags _ = cmpSpec (R r (k+5) 2) (R r (k+5) 6) at h2
    rw [t.val,fg,cc,h2,condHolds_2,Refine.cmpSpec_CF,g.other 2 (by decide),g.val,
      f.regs,f.regs,sum,e.val]
    split
    · rfl
    · rename_i cond
      simp only [decide_eq_true_eq] at cond
      change ¬ _ < 0x104000000 at cond
      apply BitVec.eq_of_toNat_eq
      change 0x104000000 = _
      omega
  obtain ⟨cmp3,h3⟩ := Channel.cmp64RRStep o t.atEnd.dest 0x48 0xc2 (by decide) rfl bytes20554d
  have u : Keep r (k+8) root 0x205550 := keep t.atEnd.bank cmp3
  have v := op205550 o u.atEnd
  have ax : R r (k+8) 0 = vaAt i := by
    rw [t.other 0 (by decide),g.other 0 (by decide),f.regs,e.other 0 (by decide),start]
  have lim : R r (k+10) 1 = vaAt (i+n) := by
    change flags _ = cmpSpec (R r (k+8) 2) (R r (k+8) 0) at h3
    rw [v.val,cc,h3,condHolds_2,Refine.cmpSpec_CF,t.other 2 (by decide),g.other 2 (by decide),
      f.regs,sum,ax,ite_eq_right (by simp only [decide_eq_true_eq]; omega),u.regs,bound]
  have x : Put r (k+10) root 0x20555a 0 (R r (k+10) 0 &&& 0xfffffffffffff000) :=
    put v.atEnd.bank (Trap.andRaxImm32Step o v.atEnd.dest 0x48 0xfffff000 (by decide) bytes205554)
  obtain ⟨cmp4,h4⟩ := Channel.cmp64RRStep o x.atEnd.dest 0x48 0xc8 (by decide) rfl bytes20555a
  have y : Keep r (k+11) root 0x20555d := keep x.atEnd.bank cmp4
  have x0 : R r (k+11) 0 = vaAt i := by
    rw [x.val,v.other 0 (by decide),u.regs,ax,alignVA _ (by omega)]
  change flags _ = cmpSpec (R r (k+11) 0) (R r (k+11) 1) at h4
  rw [x0,x.other 1 (by decide),lim] at h4
  have z : Keep r (k+12) root (if n = 0 then 0x2055ef else 0x205563) := by
    have flag : cc (stage r (k+12)) 3 = decide (n = 0) := by
      rw [geFlag h4,lo,hi,Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      omega
    have edge := keep y.atEnd.bank (cond32 o y.atEnd.dest 3 0x8c _ flag bytes20555d (by decide))
    by_cases zero : n = 0
    · rw [ite_eq_left zero]; rw [decide_eq_true zero] at edge; exact edge
    · rw [ite_eq_right zero]; rw [decide_eq_false zero] at edge; exact edge
  have tr₁ := ((((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail).trans f.trail
  have tr₂ := (((((g.trail.trans t.trail).trans u.trail).trans v.trail).trans x.trail).trans y.trail).trans z.trail
  refine ⟨⟨z.atEnd,tr₁.trans tr₂⟩,?_,?_,fun j h0 h1 h2 h6 => ?_⟩
  · rw [z.regs,y.regs,x0]
  · rw [z.regs,y.regs,x.other 1 (by decide),lim]
  · rw [z.regs,y.regs,x.other j h0,v.other j h1,u.regs,t.other j h1,g.other j h1,f.regs,
      e.other j h6,d.other j h0,c.regs,b.other j h0,a.other j h2]

theorem unmapStart (o : Ordinary r) (h : Here r k root 0x205563)
    (di : R r k 7 = proc slot) (ax : R r k 0 = vaAt i) (cx : R r k 1 = w) (ptr : R r k 4 = sp) :
    Walk r k (k+8) root 0x20559b noWrite ∧ URegs r (k+8) slot sp w i k := by
  have a : Put r k root 0x205568 2 0x20d210 := put h.bank
    (Channel.mov32Imm32Step o h.dest 0xba (by unfold MovImmOpcode; decide) 0x20d210 bytes205563)
  have b : Put r (k+1) root 0x20556b 6 (R r (k+1) 7) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x48 0xfe (by decide) rfl bytes205568)
  have c := op20556b o b.atEnd
  have d : Put r (k+3) root 0x205572 6 (R r (k+3) 6 >>> 4) :=
    put c.atEnd.bank (Trap.shr64Imm8Step o c.atEnd.dest 0x48 0xee 4 (by decide) rfl rfl bytes20556e).1
  have e := op205572 o d.atEnd
  have f : Put r (k+5) root 0x205582 6 0xffffffff00000000 := put e.atEnd.bank
    (Dispatch.mov64Imm64Step o e.atEnd.dest 0x48 0xbe (by decide) (by unfold MovImmOpcode; decide)
      0xffffffff00000000 bytes205578)
  have g : Put r (k+6) root 0x20558c 8 0xffff800000003000 := put f.atEnd.bank
    (Dispatch.mov64Imm64Step o f.atEnd.dest 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0xffff800000003000 bytes205582)
  have t : Keep r (k+7) root 0x20559b := keep g.atEnd.bank (jump8 o g.atEnd.dest 0x0d bytes20558c (by decide))
  have eq (j : BitVec 5) (x : j ≠ 2) (y : j ≠ 6) (z : j ≠ 8) : R r (k+8) j = R r k j := by
    rw [t.regs,g.other j z,f.other j y,e.other j x,d.other j y,c.other j y,b.other j y,a.other j x]
  refine ⟨⟨t.atEnd,((((((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail).trans
    f.trail).trans g.trail).trans t.trail⟩,(eq 7 (by decide) (by decide) (by decide)).trans di,?_,?_,
    (eq 0 (by decide) (by decide) (by decide)).trans ax,(eq 1 (by decide) (by decide) (by decide)).trans cx,
    (eq 4 (by decide) (by decide) (by decide)).trans ptr,fun j hj => eq j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide))⟩
  · rw [t.regs,g.other 2 (by decide),f.other 2 (by decide),e.val,d.val,c.val,b.val,b.other 2 (by decide),
      a.val,a.other 7 (by decide),di]
    exact Transfer.recover slot
  · rw [t.regs,g.other 6 (by decide),f.val]

end VmClock
end JobChannel.HTTPS.Agent.Low
