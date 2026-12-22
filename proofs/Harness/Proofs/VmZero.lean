import Harness.Proofs.VmZeroWord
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

open _root_.JobChannel.HTTPS.Agent.Low.Direct (directOffset)

theorem op206f55 (o : Ordinary r) (h : Here r k root 0x206f55) :
    Put r k root 0x206f58 0 (R r k 0 + R r k 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x206f58
    (add_r64_r64_effect_step 0x206f55 0x48 0xf8 (by decide) rfl)
    (add_r64_r64_effect_exact 0x206f55 0x48 0xf8 (by decide) rfl)
    h.dest.pc bytes206f55 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

theorem op206f5b (o : Ordinary r) (h : Here r k root 0x206f5b) :
    Put r k root 0x206f5f 0 (if cc (stage r k) 4 then R r k 7 else R r k 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x206f5f
    (cmov_r64_r64_effect_step 0x206f5b 4 0x48 (by decide) 0xc7 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact 0x206f5b 4 0x48 (by decide) 0xc7 rfl (cc (stage r k) 4))
    ⟨h.dest.pc,rfl⟩ bytes206f5b rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem nop15 (o : Ordinary r) (h : Here r k root 0x206f61) :
    Keep r k root 0x206f70 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  let pre : List UInt8 := [0x66,0x66,0x66,0x66,0x66,0x66,0x2e]
  have hlen : nopMemLen pre am = 15 := by decide
  obtain ⟨t,step,e⟩ := plain h.dest 0x206f70
    (nop_m_effect_step 0x206f61 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x206f61 pre (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.dest.pc (by rw [show encodeNopM pre am = [0x66,0x66,0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] by decide]; exact bytes206f61) (by rw [hlen]; rfl) rfl
  exact keep h.bank (Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl))

def Zeroed (m : Ram) (a : Word) (n : Nat) := ∀ j < n, m[a + num j]? = some 0

theorem Zeroed.move {m m' : Ram} (z : Zeroed m a n) (pg : PhysPage m a) (bound : n ≤ 4096)
    (hi : High m' m) : Zeroed m' a n := by
  intro j hj
  have := pg.lo
  rw [hi _ (.inr (by rw [pg.addr (by omega)]; omega))]
  exact z j hj

theorem zeroLoop (o : Ordinary r) (h : Here r k root 0x206f70) (map : Direct.Mapped r k root)
    (page : PhysPage (M r k) a) (ax : R r k 0 = a + directOffset) (cx : R r k 1 = 0)
    (n : Nat) (bd : n ≤ 512) :
    let l := k+4*n
    Walk r k l root (if n = 512 then 0x206f84 else 0x206f70) (area a 4096) ∧
    Direct.Mapped r l root ∧ PhysPage (M r l) a ∧ Zeroed (M r l) a (n*8) ∧
    R r l 1 = num n ∧ ∀ j, j ≠ 1 → R r l j = R r k j := by
  induction n with
  | zero =>
    exact ⟨⟨h,Trail.refl⟩,map,page,fun _ lt => False.elim (Nat.not_lt_zero _ lt),cx,fun _ _ => rfl⟩
  | succ n ih =>
    let l := k+4*n
    obtain ⟨walk,map',pg,z,idx,regs⟩ := ih (by omega)
    rw [ite_eq_right (by omega : n ≠ 512)] at walk
    obtain ⟨b,mb,pb,cell⟩ := zeroWord o walk.atEnd map' pg (by omega : n < 512)
      ((regs 0 (by decide)).trans ax) idx
    have c : Put r (l+1) root 0x206f7b 1 (R r (l+1) 1 + 1) := put b.atEnd.bank
      (Channel.inc64Step o b.atEnd.dest 0x48 0xc1 (by decide) rfl rfl bytes206f78)
    obtain ⟨cmp,hf⟩ := Channel.cmp64Imm32Step o c.atEnd.dest 0x48 0xf9 512 (by decide) rfl rfl bytes206f7b
    have d : Keep r (l+2) root 0x206f82 := keep c.atEnd.bank cmp
    have count : R r (l+2) 1 = num (n+1) := by
      rw [c.val,b.regs,idx]; exact Transfer.num_add n 1
    have flag : cc (stage r (l+3)) 5 = decide (n+1 ≠ 512) := by
      change flags _ = cmpSpec (R r (l+2) 1) (512 : Word) at hf
      rw [cc,hf,count,cmpNe,Transfer.wordNat (by omega)]
      rfl
    have e : Keep r (l+3) root (if n+1 = 512 then 0x206f84 else 0x206f70) := by
      have j := keep d.atEnd.bank (cond8 o d.atEnd.dest 5 0xec _ flag bytes206f82 (by decide))
      by_cases last : n+1 = 512
      · rw [ite_eq_left last]; rw [decide_eq_false (fun z => z last)] at j; exact j
      · rw [ite_eq_right last]; rw [decide_eq_true last] at j; exact j
    have rest := (c.trail.trans d.trail).trans e.trail
    have high := rest.high (fun _ z => False.elim z)
    have z' : Zeroed (M r (l+1)) a ((n+1)*8) := by
      intro j lt
      by_cases early : j < n*8
      · have lo := pg.lo
        rw [b.trail.byte _ (.inr (.inr (by rw [pg.addr (by omega)]; omega))) (by
          unfold area; rw [pg.addr (i := n*8) (by omega),pg.addr (i := j) (by omega)]; omega)]
        exact z j early
      · have eq : a + num j = a + num (n*8) + num (j-n*8) := by
          rw [BitVec.add_assoc,Transfer.num_add,show n*8 + (j-n*8) = j by omega]
        rw [eq]
        exact cell _ (by omega)
    dsimp only
    rw [show k+4*n.succ = l+4 by unfold l; omega]
    refine ⟨⟨e.atEnd,(walk.trail.trans (b.trail.widen ?_)).after rest⟩,
      mappedMove mb rest (e.fixed.trans (d.fixed.trans c.fixed)) (fun _ _ z => z),
      pb.move high,z'.move pb (by omega) high,?_,fun j ne => ?_⟩
    · unfold area
      rw [pg.addr (by omega)]
      omega
    · rw [e.regs,d.regs,count]
    · rw [e.regs,d.regs,c.other j ne,b.regs,regs j ne]

theorem zeroStart (o : Ordinary r) (h : Here r k root 0x206f40)
    (map : Direct.Mapped r k root) (page : PhysPage (M r k) a) (di : R r k 7 = a)
    (ptr : R r k 4 = sp) (room : Room sp 8) :
    Walk r k (k+10) root 0x206f70 (localStack sp) ∧ Direct.Mapped r (k+10) root ∧
    R r (k+10) 0 = a + directOffset ∧ R r (k+10) 1 = 0 ∧ R r (k+10) 4 = down sp 8 ∧
    Contains (M r (k+10)) (down sp 8) (R r k 5) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → j ≠ 5 → R r (k+10) j = R r k j := by
  have pos : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have pass : Pushed r k root 0x206f41 (down sp 8) (R r k 5) :=
    push o h.dest pos (room.push h.bank 8 (by decide)) 0x55 (by unfold PushOpcode; decide) bytes206f40
  have b := pushed h.bank pass
  have c : Put r (k+1) root 0x206f44 5 (R r (k+1) 4) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x48 0xe5 (by decide) rfl bytes206f41)
  have d : Put r (k+2) root 0x206f47 1 (R r (k+2) 7) := put c.atEnd.bank
    (Channel.mov64RRStep o c.atEnd.dest 0x48 0xf9 (by decide) rfl bytes206f44)
  have e : Put r (k+3) root 0x206f4b 1 (R r (k+3) 1 >>> 32) := put d.atEnd.bank
    (Trap.shr64Imm8Step o d.atEnd.dest 0x48 0xe9 32 (by decide) rfl rfl bytes206f47).1
  have f : Put r (k+4) root 0x206f55 0 directOffset := put e.atEnd.bank
    (Dispatch.mov64Imm64Step o e.atEnd.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0xffff800000000000 bytes206f4b)
  have g := op206f55 o f.atEnd
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o g.atEnd.dest 0x48 0xc9 (by decide) rfl rfl bytes206f58
  have x : Keep r (k+6) root 0x206f5b := keep g.atEnd.bank test
  have flag : cc (stage r (k+7)) 4 = false := by
    change cc _ 4 = decide (R r (k+6) 1 = 0) at hz
    rw [hz,g.other 1 (by decide),f.other 1 (by decide),e.val,d.val,c.other 7 (by decide),b.other 7 (by decide),di]
    apply decide_eq_false
    rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := page.lo
    change _ ≠ 0
    omega
  have y := op206f5b o x.atEnd
  have z : Put r (k+8) root 0x206f61 1 0 := put y.atEnd.bank
    (Channel.xor32SelfStep o y.atEnd.dest 0xc9 rfl rfl bytes206f5f)
  have t := nop15 o z.atEnd
  have tr := (((((((c.trail.trans d.trail).trans e.trail).trans f.trail).trans g.trail).trans x.trail).trans
    y.trail).trans z.trail).trans t.trail
  have bot := room.lo
  have saved : Trail r k (k+10) (localStack sp) :=
    (b.trail.widen (by unfold area localStack; rw [room.downNat 8 (by decide)]; omega)).after tr
  have fixed := t.fixed.trans (z.fixed.trans (y.fixed.trans (x.fixed.trans (g.fixed.trans
    (f.fixed.trans (e.fixed.trans (d.fixed.trans (c.fixed.trans pass.high.fixed))))))))
  refine ⟨⟨t.atEnd,saved⟩,mappedMove map saved fixed ?_,?_,?_,?_,b.top.move tr.below,fun j h0 h1 h4 h5 => ?_⟩
  · intro j hj
    have lo : 0x1a00000 ≤ j.toNat := hj.1
    have := room.hi
    unfold localStack; omega
  · rw [t.regs,z.other 0 (by decide),y.val,flag,ite_eq_right (by decide),x.regs,g.val,f.val,
      f.other 7 (by decide),e.other 7 (by decide),d.other 7 (by decide),c.other 7 (by decide),
      b.other 7 (by decide),di,BitVec.add_comm]
  · rw [t.regs,z.val]
  · rw [t.regs,z.other 4 (by decide),y.other 4 (by decide),x.regs,g.other 4 (by decide),
      f.other 4 (by decide),e.other 4 (by decide),d.other 4 (by decide),c.other 4 (by decide),b.ptr]
  · rw [t.regs,z.other j h1,y.other j h0,x.regs,g.other j h0,f.other j h0,e.other j h1,
      d.other j h1,c.other j h5,b.other j h4]

end VmClock
open VmClock

private theorem zeroBlock (o : Ordinary r) (h : Here r k root 0x206f70) (map : Direct.Mapped r k root)
    (page : PhysPage (M r k) a) (ax : R r k 0 = a + Direct.directOffset) (cx : R r k 1 = 0) :
    ∃ l, l = k+4*512 ∧ Walk r k l root 0x206f84 (area a 4096) ∧
      PhysPage (M r l) a ∧ Zeroed (M r l) a 4096 ∧ ∀ j, j ≠ 1 → R r l j = R r k j := by
  obtain ⟨body,_,post,zero,_,still⟩ := zeroLoop o h map page ax cx 512 (by decide)
  rw [ite_eq_left rfl] at body
  exact ⟨_,rfl,body,post,zero,still⟩

theorem kzero_page (o : Ordinary r) (h : Here r k root 0x206f40)
    (map : Direct.Mapped r k root) (page : PhysPage (M r k) a) (di : R r k 7 = a)
    (ptr : R r k 4 = sp) (room : Room sp 8) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) :
    Walk r k (k+2060) root ret (fun y => localStack sp y ∨ area a 4096 y) ∧
    R r (k+2060) 4 = sp + 8 ∧ Zeroed (M r (k+2060)) a 4096 ∧
    PhysPage (M r (k+2060)) a ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → R r (k+2060) j = R r k j := by
  obtain ⟨start,map',ax,cx,ps,bp,regs⟩ := zeroStart o h map page di ptr room
  have hi := room.hi
  have lo := page.lo
  have pre := page.move (start.trail.high (by unfold localStack; omega))
  obtain ⟨l,len,body,post,zero,still⟩ := zeroBlock o start.atEnd map' pre ax cx
  rw [show k+2060 = l+2 by omega]
  have below : Below (M r l) (M r (k+10)) := by
    intro x hx
    exact body.trail.byte x (.inl hx) (by unfold area; omega)
  have b : Popped r l root 0x206f85 (down sp 8) 5 (R r k 5) :=
    pop o body.atEnd.dest ((still 4 (by decide)).trans ps) (bp.move below)
      0x5d (by unfold PopOpcode; decide) (by decide) bytes206f84
  have bw := sameWalk body.atEnd.bank b.toNext
  have preRet : Trail r k (l+1) (fun y => localStack sp y ∨ area a 4096 y) :=
    (start.trail.join body.trail).after bw.trail
  have retTop : Contains (M r (l+1)) sp ret := by
    apply top.above (Nat.le_refl _)
    intro x le hx
    exact preRet.byte x (.inl hx) (by unfold localStack area; omega)
  have c := returning o bw.atEnd (b.ptr.trans (BitVec.sub_add_cancel sp 8)) retTop low bytes206f85
  have after := (bw.trail.trans c.trail).high (fun _ z => False.elim z)
  refine ⟨⟨c.atEnd,preRet.after c.trail⟩,c.val,zero.move post (by decide) after,post.move after,?_⟩
  intro j x y z
  by_cases eq : j = 5
  · subst j; exact (c.other 5 (by decide)).trans b.val
  · exact (c.other j z).trans ((b.regs j eq z).trans ((still j y).trans (regs j x y z eq)))

end JobChannel.HTTPS.Agent.Low
