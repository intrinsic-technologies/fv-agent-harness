import Harness.Proofs.PipeCopyReturn
import Harness.Proofs.VmArch
import Harness.Proofs.TransferAddressOps
import Harness.Proofs.TransferRangeOps
import Harness.Proofs.TransferTranslateOps
import X86Proofs.Instructions.And.Generated.Imm8.Triple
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

open Startup Startup.Window

def inWindow (v : Word) := 0x100000000 ≤ v.toNat ∧ v.toNat < 0x104000000
instance (v : Word) : Decidable (inWindow v) := by unfold inWindow; infer_instance

def entryOf (s : Fin 16) (v : Word) := Transfer.pte (Transfer.homeOf s) (page v.toNat)
def presentBit (m : Ram) (s : Fin 16) (v : Word) : Word :=
  ((memLoad m (entryOf s v) 32) &&& 1).setWidth 64

theorem entryBounds (s : Fin 16) {v : Word} (ok : inWindow v) :
    (entryOf s v).toNat = (Transfer.ptBase s).toNat + page v.toNat * 8 ∧
    page v.toNat < 16384 ∧ 0x1a00000 ≤ (entryOf s v).toNat ∧
    (entryOf s v).toNat + 8 ≤ 0x21a00000 := by
  have bd : 0x1a00000 ≤ (Transfer.ptBase s).toNat ∧
      (Transfer.ptBase s).toNat + 16384*8 ≤ 0x21a00000 := by revert s; decide +kernel
  have idx : page v.toNat < 16384 := by
    unfold inWindow at ok
    unfold page startVA
    omega
  rw [entryOf,←Transfer.ptAddress,BitVec.toNat_add,Transfer.wordNat (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,idx,by omega,by omega⟩

private theorem guard (o : Ordinary r) (h : Here r k root 0x205370) :
    Walk r k (k+5) root (if inWindow (R r k 6) then 0x20537f else 0x2053d7) noWrite ∧
    R r (k+5) 0 = 0 ∧ ∀ j, j ≠ 0 → j ≠ 1 → R r (k+5) j = R r k j := by
  have a : Put r k root 0x205373 1 (R r k 6) := put h.bank
    (Channel.mov64RRStep o h.dest 0x48 0xf1 (by decide) rfl bytes205370)
  have b : Put r (k+1) root 0x205377 1 (R r (k+1) 1 >>> 26) := put a.atEnd.bank
    (Trap.shr64Imm8Step o a.atEnd.dest 0x48 0xe9 0x1a (by decide) rfl rfl bytes205373).1
  have c : Put r (k+2) root 0x205379 0 0 := put b.atEnd.bank
    (Channel.xor32SelfStep o b.atEnd.dest 0xc0 rfl rfl bytes205377)
  obtain ⟨cmp,hf⟩ := Dispatch.cmp64Imm8Step o c.atEnd.dest 0x48 0xf9 0x40 (by decide) rfl rfl bytes205379
  have d : Keep r (k+3) root 0x20537d := keep c.atEnd.bank cmp
  change flags _ = cmpSpec (R r (k+3) 1) (64 : Word) at hf
  rw [c.other 1 (by decide),b.val,a.val] at hf
  have flag : cc (stage r (k+4)) 5 = decide (¬inWindow (R r k 6)) := by
    rw [cc,hf,cmpNe,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    change _ / _ ≠ 64 ↔ _
    unfold inWindow
    omega
  have e : Keep r (k+4) root (if inWindow (R r k 6) then 0x20537f else 0x2053d7) := by
    have u := keep d.atEnd.bank (cond8 o d.atEnd.dest 5 0x58 _ flag bytes20537d (by decide))
    by_cases ok : inWindow (R r k 6) <;> simp only [ok,not_true_eq_false,not_false_eq_true,
      decide_true,decide_false,↓reduceIte,Bool.false_eq_true] at u ⊢ <;> exact u
  refine ⟨⟨e.atEnd,(((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail⟩,
    ?_,fun j x y => ?_⟩
  · rw [e.regs,d.regs,c.val]
  · rw [e.regs,d.regs,c.other j x,b.other j y,a.other j y]

private theorem addOffset (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x01,0xc6]) :
    Changed r k root (p+3) 6 (reg (stage r k) 6 + reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x48 0xc6 (by decide) rfl)
    (add_r64_r64_effect_exact p 0x48 0xc6 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

private theorem addRoot (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x01,0xc7]) :
    Changed r k root (p+3) 7 (reg (stage r k) 7 + reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x48 0xc7 (by decide) rfl)
    (add_r64_r64_effect_exact p 0x48 0xc7 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

private theorem chooseRoot (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x0f,0x44,0xf9]) :
    Changed r k root (p+4) 7 (if cc (stage r k) 4 then reg (stage r k) 1 else reg (stage r k) 7) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 4 0x48 (by decide) 0xf9 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact p 4 0x48 (by decide) 0xf9 rfl (cc (stage r k) 4))
    ⟨h.pc,rfl⟩ part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem readEntry (o : Ordinary r) (h : Here r k root 0x2053d0)
    (addr : R r k 7 + (R r k 6 <<< 3) + 0 = a) (rd : Backed (M r k) a 4) :
    Put r k root 0x2053d3 0 ((D r k a 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←addr] at rd ⊢
  let am : AddrMode := .sib 7 (some 6) 3 .none
  have rb := rd.busData
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2053d3
    (mov_r32_m32_low_effect_step_data 0x2053d0 0 am (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x2053d0 0 am (by decide) rfl rfl)
    ⟨h.dest.pc,rb.limit,rb⟩ (by unfold am; exact bytes2053d0) rfl rfl
  have v : reg t 0 = (memLoad (stage r k).external (R r k 7 + (R r k 6 <<< 3) + 0) 32).setWidth 64 :=
    e.writes
  rw [Backed.load (n := 32) rb,stage_ram] at v
  refine put h.bank (Fetched.change edge o v ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem bitZero (o : Ordinary r) (h : Here r k root 0x2053d3) :
    Put r k root 0x2053d6 0 (((R r k 0).setWidth 32 &&& 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x2053d6
    (and_r32_imm8_effect_step 0x2053d3 0xe0 1 rfl rfl)
    (and_r32_imm8_effect_exact 0x2053d3 0xe0 1 rfl rfl)
    h.dest.pc bytes2053d3 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem lookup (o : Ordinary r) (h : Here r k root 0x205380)
    (di : R r k 7 = proc slot) (si : R r k 6 = w) (ok : inWindow w)
    (row : Transfer.Row slot (M r k)) (rd : Backed (M r k) (entryOf slot w) 4) :
    Walk r k (k+18) root 0x2053d6 noWrite ∧
    R r (k+18) 0 = presentBit (M r k) slot w ∧ R r (k+18) 4 = R r k 4 ∧
      ∀ x, callee x → x ≠ 5 → R r (k+18) x = R r k x := by
  have a : Put r k root 0x205383 5 (R r k 4) := put h.bank
    (Channel.mov64RRStep o h.dest 0x48 0xe5 (by decide) rfl bytes205380)
  have b : Put r (k+1) root 0x20538d 0 0xffffffff00000000 := put a.atEnd.bank
    (Dispatch.mov64Imm64Step o a.atEnd.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0xffffffff00000000 bytes205383)
  have c : Put r (k+2) root 0x205390 6 (R r (k+2) 6 + R r (k+2) 0) :=
    put b.atEnd.bank (addOffset o b.atEnd.dest bytes20538d)
  obtain ⟨d,_,idx0,regs⟩ := extractSlot o c.atEnd
    (slot := slot) (by rw [c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),di])
    bytes205390 bytes205395 bytes205398 bytes20539c
  have pre := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have rw' := row.preserve (mem' := M r (k+7)) (fun x hx => pre.below x (by omega))
  have e : Put r (k+7) root 0x2053aa 0 (c6iMetalLayout.slotPml4 slot) := by
    rw [←rw'.slotPml4]
    exact put d.atEnd.bank (Dispatch.load64Step o d.atEnd.dest 0x48 (by decide) 0
      (.abs (some 0) 3 0x20d120) (by decide) rfl rfl bytes2053a2
      (by change (R r (k+7) 0 <<< 3) + 0x20d120 = _; rw [idx0]; rfl) rw'.pml4Read)
  have f : Put r (k+8) root 0x2053b1 1 (R r (k+8) 0 + 0x3000) :=
    put e.atEnd.bank (Transfer.op5a8b o e.atEnd.dest bytes2053aa)
  have g : Put r (k+9) root 0x2053b4 2 (R r (k+9) 1) :=
    put f.atEnd.bank (Transfer.op5a92 o f.atEnd.dest bytes2053b1)
  have i : Put r (k+10) root 0x2053b8 2 (R r (k+10) 2 >>> 32) :=
    put g.atEnd.bank (Trap.shr64Imm8Step o g.atEnd.dest 0x48 0xea 32 (by decide) rfl rfl bytes2053b4).1
  have j : Put r (k+11) root 0x2053c2 7 0xffff800000003000 :=
    put i.atEnd.bank (Transfer.op58f9 o i.atEnd.dest bytes2053b8)
  have m : Put r (k+12) root 0x2053c5 7 (R r (k+12) 7 + R r (k+12) 0) :=
    put j.atEnd.bank (addRoot o j.atEnd.dest bytes2053c2)
  obtain ⟨test,hz⟩ := Transfer.testDx o m.atEnd.dest bytes2053c5
  have n : Keep r (k+13) root 0x2053c8 := keep m.atEnd.bank test
  have z : cc (stage r (k+14)) 4 = true := by
    change cc _ 4 = decide (R r (k+13) 2 = 0) at hz
    rw [hz,m.other 2 (by decide),j.other 2 (by decide),i.val,g.val,f.val,e.val,
      show (c6iMetalLayout.slotPml4 slot + 0x3000) >>> 32 = 0 from Transfer.ptLow slot]
    rfl
  have u : Put r (k+14) root 0x2053cc 7 (if cc (stage r (k+14)) 4 then R r (k+14) 1 else R r (k+14) 7) :=
    put n.atEnd.bank (chooseRoot o n.atEnd.dest bytes2053c8)
  have v : Put r (k+15) root 0x2053d0 6 (R r (k+15) 6 >>> 12) := put u.atEnd.bank
    (Trap.shr64Imm8Step o u.atEnd.dest 0x48 0xee 12 (by decide) rfl rfl bytes2053cc).1
  have addr : R r (k+16) 7 + (R r (k+16) 6 <<< 3) + 0 = entryOf slot w := by
    have pte := Transfer.pteOffset (buf := w) (live := fun _ => true) ⟨ok.1,ok.2,rfl⟩
    rw [v.other 7 (by decide),u.val,z,ite_eq_left rfl,n.regs,m.other 1 (by decide),
      j.other 1 (by decide),i.other 1 (by decide),g.other 1 (by decide),f.val,e.val,
      v.val,u.other 6 (by decide),n.regs,m.other 6 (by decide),j.other 6 (by decide),
      i.other 6 (by decide),g.other 6 (by decide),f.other 6 (by decide),e.other 6 (by decide),
      regs 6 (by decide) (by decide),c.val,b.val,b.other 6 (by decide),a.other 6 (by decide),si,
      BitVec.add_comm w,pte,show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x]
    exact Transfer.ptAddress slot _
  have tr := (((pre.trans e.trail).trans (f.trail.trans g.trail)).trans
    ((i.trail.trans j.trail).trans (m.trail.trans n.trail))).trans (u.trail.trans v.trail)
  have eq (t : Nat) (lt : t < 4) : (M r (k+16))[entryOf slot w + num t]? =
      (M r k)[entryOf slot w + num t]? := by
    have bd := entryBounds slot ok
    exact tr.byte _ (.inr (.inl (by unfold num; rw [rd.addr lt]; omega))) id
  have x := readEntry o v.atEnd addr ⟨rd.lo,rd.hi,fun t lt => by have et := eq t lt; unfold num at et; rw [et]; exact rd.live t lt⟩
  have y := bitZero o x.atEnd
  refine ⟨⟨y.atEnd,(tr.trans x.trail).trans y.trail⟩,?_,?_,?_⟩
  · have same : D r (k+16) (entryOf slot w) 32 = D r k (entryOf slot w) 32 := loadEq _ _ eq
    rw [y.val,x.val,same,Transfer.trim32]
    rfl
  · rw [y.other 4 (by decide),x.other 4 (by decide),v.other 4 (by decide),u.other 4 (by decide),
      n.regs,m.other 4 (by decide),j.other 4 (by decide),i.other 4 (by decide),g.other 4 (by decide),
      f.other 4 (by decide),e.other 4 (by decide),regs 4 (by decide) (by decide),
      c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide)]

  · intro t ht ne
    have t0 : t ≠ 0 := fun e => absurd (e ▸ ht : callee 0) (by unfold callee; decide)
    have t1 : t ≠ 1 := fun e => absurd (e ▸ ht : callee 1) (by unfold callee; decide)
    have t2 : t ≠ 2 := fun e => absurd (e ▸ ht : callee 2) (by unfold callee; decide)
    have t6 : t ≠ 6 := fun e => absurd (e ▸ ht : callee 6) (by unfold callee; decide)
    have t7 : t ≠ 7 := fun e => absurd (e ▸ ht : callee 7) (by unfold callee; decide)
    rw [y.other t t0,x.other t t0,v.other t t6,u.other t t7,n.regs,m.other t t7,j.other t t7,
      i.other t t2,g.other t t2,f.other t t1,e.other t t0,regs t t0 t7,c.other t t6,b.other t t0,a.other t ne]

end VmClock
open VmClock

theorem user_page_mapped_regs (o : Ordinary r) (h : Here r k root 0x205370)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 8)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (row : Transfer.Row slot (M r k))
    (readable : inWindow (R r k 6) → Backed (M r k) (entryOf slot (R r k 6)) 4) :
    if inWindow (R r k 6) then
      Returned r k (k+26) root ret sp (presentBit (M r k) slot (R r k 6)) (area (down sp 8) 8) ∧
      ∀ x, callee x → x ≠ 4 → R r (k+26) x = R r k x
    else Returned r k (k+6) root ret sp 0 noWrite := by
  obtain ⟨a,ax,regs⟩ := VmClock.guard o h
  split
  next ok =>
    rw [ite_eq_left ok] at a
    have pos : R r (k+5) 4 - 8 = down sp 8 := by rw [regs 4 (by decide) (by decide),ptr]; rfl
    have u : Pushed r (k+5) root 0x205380 (down sp 8) (R r (k+5) 5) :=
      push o a.atEnd.dest pos (room.push a.atEnd.bank 8 (by decide)) 0x55 (by unfold PushOpcode; decide) bytes20537f
    have b := pushed a.atEnd.bank u
    have tr := a.trail.before b.trail
    have rd := readable ok
    have lo := room.lo
    have eq (t : Nat) (lt : t < 4) : (M r (k+6))[entryOf slot (R r k 6) + num t]? =
        (M r k)[entryOf slot (R r k 6) + num t]? := by
      have bd := entryBounds slot ok
      apply tr.byte _ (.inr (.inl (by unfold num; rw [rd.addr lt]; omega)))
      unfold area num
      rw [rd.addr lt,room.downNat 8 (by decide)]
      have := room.hi
      omega
    have row' := row.preserve (mem' := M r (k+6)) (by
      intro x hx
      apply tr.byte x (.inl (by omega))
      unfold area
      rw [room.downNat 8 (by decide)]
      omega)
    obtain ⟨c,ans,rsp,upper⟩ := VmClock.lookup o b.atEnd
      (by rw [b.other 7 (by decide),regs 7 (by decide) (by decide),di])
      ((b.other 6 (by decide)).trans (regs 6 (by decide) (by decide))) ok row'
      ⟨rd.lo,rd.hi,fun t lt => by have et := eq t lt; unfold num at et; rw [et]; exact rd.live t lt⟩
    have d : Popped r (k+24) root 0x2053d7 (down sp 8) 5 (R r (k+5) 5) :=
      pop o c.atEnd.dest (rsp.trans b.ptr) (b.top.move c.trail.below) 0x5d
        (by unfold PopOpcode; decide) (by decide) bytes2053d6
    have dw := sameWalk c.atEnd.bank d.toNext
    have same : D r (k+6) (entryOf slot (R r k 6)) 32 = D r k (entryOf slot (R r k 6)) 32 :=
      loadEq _ _ eq
    have trail := tr.after (c.trail.trans dw.trail)
    have stk : Contains (M r (k+25)) sp ret := top.above (Nat.le_refl _) (by
      intro x ge hi
      apply trail.byte x (.inl hi)
      unfold area
      rw [room.downNat 8 (by decide)]
      omega)
    have t := returning o dw.atEnd (d.ptr.trans (BitVec.sub_add_cancel sp 8)) stk low bytes2053d7
    refine ⟨⟨⟨t.atEnd,trail.after t.trail⟩,t.val,(t.other 0 (by decide)).trans
      ((d.regs 0 (by decide) (by decide)).trans (ans.trans
        (congrArg (fun x : BitVec 32 => (x &&& 1).setWidth 64) same)))⟩,?_⟩
    intro x hx ne
    by_cases bp : x = 5
    · subst x
      exact (t.other 5 (by decide)).trans (d.val.trans (regs 5 (by decide) (by decide)))
    have x0 : x ≠ 0 := fun e => absurd (e ▸ hx : callee 0) (by unfold callee; decide)
    have x1 : x ≠ 1 := fun e => absurd (e ▸ hx : callee 1) (by unfold callee; decide)
    exact (t.other x ne).trans ((d.regs x bp ne).trans ((upper x hx bp).trans ((b.other x ne).trans (regs x x0 x1))))
  next bad =>
    rw [ite_eq_right bad] at a
    exact sameRet o a.atEnd a.trail ((regs 4 (by decide) (by decide)).trans ptr) top low ax bytes2053d7

end JobChannel.HTTPS.Agent.Low
