import Harness.Proofs.HugeGuard
import Harness.Proofs.PipeCopyReturn
import X86Proofs.Instructions.And.Generated.Imm8.Triple

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k : Nat} {sp ret root : Word} {slot : Fin 16}

namespace VmClock

variable {v a : Word}

private theorem readHugeEntry (o : Ordinary r) (h : Here r k root 0x20791c)
    (addr : R r k 7 + (R r k 6 <<< 3) + 0 = a) (rd : Backed (M r k) a 4) :
    Put r k root 0x20791f 0 ((D r k a 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←addr] at rd ⊢
  let am : AddrMode := .sib 7 (some 6) 3 .none
  have rb := rd.busData
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20791f
    (mov_r32_m32_low_effect_step_data 0x20791c 0 am (by decide) rfl rfl)
    (mov_r32_m32_low_effect_exact_data 0x20791c 0 am (by decide) rfl rfl)
    ⟨h.dest.pc,rb.limit,rb⟩ (by unfold am; exact bytes20791c) rfl rfl
  have v : reg t 0 = (memLoad (stage r k).external (R r k 7 + (R r k 6 <<< 3) + 0) 32).setWidth 64 :=
    e.writes
  rw [Backed.load (n := 32) rb,stage_ram] at v
  refine put h.bank (Fetched.change edge o v ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem hugeBitZero (o : Ordinary r) (h : Here r k root 0x20791f) :
    Put r k root 0x207922 0 (((R r k 0).setWidth 32 &&& 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x207922
    (and_r32_imm8_effect_step 0x20791f 0xe0 1 rfl rfl)
    (and_r32_imm8_effect_exact 0x20791f 0xe0 1 rfl rfl)
    h.dest.pc bytes20791f rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem hugeLookup (o : Ordinary r) (h : Here r k root 0x2078ef)
    (cx : R r k 1 = idx slot) (si : R r k 6 = num (hugeIndex v))
    (lt : hugeIndex v < 16384) (row : HugeData slot (M r k))
    (rd : Backed (M r k) (hugePde slot (hugeIndex v)) 4) :
    Walk r k (k+11) root 0x207922 noWrite ∧
    R r (k+11) 0 = hugeBit (M r k) slot v ∧ R r (k+11) 4 = R r k 4 ∧
      ∀ x, callee x → x ≠ 5 → R r (k+11) x = R r k x := by
  have a : Put r k root 0x2078f2 5 (R r k 4) := put h.bank
    (Channel.mov64RRStep o h.dest 0x48 0xe5 (by decide) rfl bytes2078ef)
  have tab := row.preserve (mem' := M r (k+1)) (fun x hx => a.trail.below x (by omega))
  have b : Put r (k+1) root 0x2078fa 0 (c6iMetalLayout.slotPml4 slot) := by
    rw [←tab.slotPml4]
    exact put a.atEnd.bank (Dispatch.load64Step o a.atEnd.dest 0x48 (by decide) 0
      (.abs (some 1) 3 0x20d120) (by decide) rfl rfl bytes2078f2
      (by change (R r (k+1) 1 <<< 3) + 0x20d120 = _; rw [a.other 1 (by decide),cx]; rfl) tab.pml4Read)
  have c : Put r (k+2) root 0x207901 1 (R r (k+2) 0 + 0x23000) := put b.atEnd.bank
    (Channel.lea64Step o b.atEnd.dest 0x48 (by decide) 1 (.base 0 (.d32 0x23000)) (by decide)
      rfl rfl bytes2078fa)
  have d : Put r (k+3) root 0x207904 2 (R r (k+3) 1) := put c.atEnd.bank
    (Channel.mov64RRStep o c.atEnd.dest 0x48 0xca (by decide) rfl bytes207901)
  have e : Put r (k+4) root 0x207908 2 (R r (k+4) 2 >>> 32) := put d.atEnd.bank
    (Trap.shr64Imm8Step o d.atEnd.dest 0x48 0xea 32 (by decide) rfl rfl bytes207904).1
  have f : Put r (k+5) root 0x207912 7 0xffff800000023000 := put e.atEnd.bank
    (Dispatch.mov64Imm64Step o e.atEnd.dest 0x48 0xbf (by decide) (by unfold MovImmOpcode; decide)
      0xffff800000023000 bytes207908)
  have g : Put r (k+6) root 0x207915 7 (R r (k+6) 7 + R r (k+6) 0) :=
    put f.atEnd.bank (hugeAdd o f.atEnd.dest 0x48 0xc7 (by decide) rfl bytes207912)
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o g.atEnd.dest 0x48 0xd2 (by decide) rfl rfl bytes207915
  have m : Keep r (k+7) root 0x207918 := keep g.atEnd.bank test
  have z : cc (stage r (k+8)) 4 = true := by
    change cc _ 4 = decide (R r (k+7) 2 = 0) at hz
    rw [hz,g.other 2 (by decide),f.other 2 (by decide),e.val,d.val,c.val,b.val,hugeTableLow]
    rfl
  have t : Put r (k+8) root 0x20791c 7
      (if cc (stage r (k+8)) 4 then R r (k+8) 1 else R r (k+8) 7) :=
    put m.atEnd.bank (hugeCmov o m.atEnd.dest 4 0x48 0xf9 (by decide) rfl bytes207918)
  have addr : R r (k+9) 7 + (R r (k+9) 6 <<< 3) + 0 = hugePde slot (hugeIndex v) := by
    rw [t.val,z,ite_eq_left rfl,m.regs,g.other 1 (by decide),f.other 1 (by decide),
      e.other 1 (by decide),d.other 1 (by decide),c.val,b.val,
      t.other 6 (by decide),m.regs,g.other 6 (by decide),f.other 6 (by decide),
      e.other 6 (by decide),d.other 6 (by decide),c.other 6 (by decide),
      b.other 6 (by decide),a.other 6 (by decide),si]
    exact hugePdeIndex slot _
  have first := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have tr := ((((first.trans e.trail).trans f.trail).trans g.trail).trans m.trail).trans t.trail
  have eq (j : Nat) (hj : j < 4) :
      (M r (k+9))[hugePde slot (hugeIndex v) + num j]? =
        (M r k)[hugePde slot (hugeIndex v) + num j]? := by
    have bd := hugePdeBounds slot lt
    exact tr.byte _ (.inr (.inl (by unfold num; rw [rd.addr hj]; omega))) id
  have x := readHugeEntry o t.atEnd addr
    ⟨rd.lo,rd.hi,fun j hj => by have et := eq j hj; unfold num at et; rw [et]; exact rd.live j hj⟩
  have y := hugeBitZero o x.atEnd
  have regs (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) (j5 : j ≠ 5) (j7 : j ≠ 7) :
      R r (k+11) j = R r k j := by
    rw [y.other j j0,x.other j j0,t.other j j7,m.regs,g.other j j7,f.other j j7,
        e.other j j2,d.other j j2,c.other j j1,b.other j j0,a.other j j5]
  refine ⟨⟨y.atEnd,(tr.trans x.trail).trans y.trail⟩,?_,
    regs 4 (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  · have same : D r (k+9) (hugePde slot (hugeIndex v)) 32 =
        D r k (hugePde slot (hugeIndex v)) 32 := loadEq _ _ eq
    rw [y.val,x.val,same,Transfer.trim32]
    rfl
  · intro j hj ne
    have sep : ∀ j : BitVec 5, callee j → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 := by decide +kernel
    obtain ⟨j0,j1,j2,j7⟩ := sep j hj
    exact regs j j0 j1 j2 ne j7

end VmClock
open VmClock

theorem user_huge_mapped_regs (o : Ordinary r) (h : Here r k root 0x207880)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 8)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (row : HugeData slot (M r k))
    (readable : hugeVa slot (R r k 6).toNat →
      Backed (M r k) (hugePde slot (hugeIndex (R r k 6))) 4) :
    if hugeVa slot (R r k 6).toNat then
      Returned r k (k+36) root ret sp (hugeBit (M r k) slot (R r k 6)) (area (down sp 8) 8) ∧
      ∀ x, callee x → x ≠ 4 → R r (k+36) x = R r k x
    else Returned r k (k + (if (R r k 6).toNat < hugeVaBase then 5 else 23)) root ret sp 0 noWrite := by
  obtain ⟨a,ax,ra⟩ := hugeBaseGuard o h
  by_cases small : (R r k 6).toNat < hugeVaBase
  · have bad : ¬hugeVa slot (R r k 6).toNat := fun ok =>
      Nat.not_lt_of_ge (Hybrid.huge_index.mp ok).1 small
    rw [ite_eq_left small] at a
    rw [ite_eq_right bad,ite_eq_left small]
    exact sameRet o a.atEnd a.trail ((ra 4 (by decide) (by decide)).trans ptr) top low ax bytes207923
  rw [ite_eq_right small] at a
  have row' := row.preserve (mem' := M r (k+4)) (fun x hx => a.trail.below x (by omega))
  obtain ⟨b,zero,cx,size,si,rb⟩ := hugeLoadSize o a.atEnd
    ((ra 7 (by decide) (by decide)).trans di) (ra 6 (by decide) (by decide))
    (Nat.le_of_not_lt small) row'
  obtain ⟨c,rc⟩ := hugeCompare o b.atEnd size si
  have first := (a.trail.trans b.trail).trans c.trail
  have regs (j : BitVec 5) (good : callee j) : R r (k+22) j = R r k j := by
    have sep : ∀ j : BitVec 5, callee j → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 7 := by decide +kernel
    obtain ⟨j0,j1,j2,j6,j7⟩ := sep j good
    exact (rc j j2 j7).trans ((rb j j0 j1 j2 j6 j7).trans (ra j j0 j1))
  have ps := (regs 4 (by unfold callee; decide)).trans ptr
  split
  next ok =>
    have valid : hugeIndex (R r k 6) < Hybrid.hugePages slot := (Hybrid.huge_index.mp ok).2
    have lt := Nat.lt_of_lt_of_le valid (Hybrid.hugePages_le slot)
    rw [ite_eq_left valid] at c
    have u : Pushed r (k+22) root 0x2078ef (down sp 8) (R r (k+22) 5) :=
      push o c.atEnd.dest (congrArg (· - 8) ps) (room.push c.atEnd.bank 8 (by decide))
        0x55 (by unfold PushOpcode; decide) bytes2078ee
    have d := pushed c.atEnd.bank u
    have tr := first.before d.trail
    have rd := readable ok
    have lo := room.lo
    have eq (j : Nat) (hj : j < 4) :
        (M r (k+23))[hugePde slot (hugeIndex (R r k 6)) + num j]? =
          (M r k)[hugePde slot (hugeIndex (R r k 6)) + num j]? := by
      have bd := hugePdeBounds slot lt
      apply tr.byte _ (.inr (.inl (by unfold num; rw [rd.addr hj]; omega)))
      unfold area num
      rw [rd.addr hj,room.downNat 8 (by decide)]
      have := room.hi
      omega
    have row'' := row.preserve (mem' := M r (k+23)) (by
      intro x hx
      apply tr.byte x (.inl (by omega))
      unfold area
      rw [room.downNat 8 (by decide)]
      omega)
    obtain ⟨read,ans,rsp,upper⟩ := VmClock.hugeLookup o d.atEnd (v := R r k 6)
      ((d.other 1 (by decide)).trans ((rc 1 (by decide) (by decide)).trans cx))
      ((d.other 6 (by decide)).trans ((rc 6 (by decide) (by decide)).trans si)) lt row''
      ⟨rd.lo,rd.hi,fun j hj => by have et := eq j hj; unfold num at et; rw [et]; exact rd.live j hj⟩
    have e : Popped r (k+34) root 0x207923 (down sp 8) 5 (R r (k+22) 5) :=
      pop o read.atEnd.dest (rsp.trans d.ptr) (d.top.move read.trail.below) 0x5d
        (by unfold PopOpcode; decide) (by decide) bytes207922
    have ew := sameWalk read.atEnd.bank e.toNext
    have same : D r (k+23) (hugePde slot (hugeIndex (R r k 6))) 32 =
        D r k (hugePde slot (hugeIndex (R r k 6))) 32 := loadEq _ _ eq
    have trail := tr.after (read.trail.trans ew.trail)
    have stk : Contains (M r (k+35)) sp ret := top.above (Nat.le_refl _) (by
      intro x ge hi
      apply trail.byte x (.inl hi)
      unfold area
      rw [room.downNat 8 (by decide)]
      omega)
    have t := returning o ew.atEnd (e.ptr.trans (BitVec.sub_add_cancel sp 8)) stk low bytes207923
    refine ⟨⟨⟨t.atEnd,trail.after t.trail⟩,t.val,(t.other 0 (by decide)).trans
      ((e.regs 0 (by decide) (by decide)).trans (ans.trans
        (congrArg (fun x : BitVec 32 => (x &&& 1).setWidth 64) same)))⟩,?_⟩
    intro j good ne
    by_cases bp : j = 5
    · subst j
      exact (t.other 5 (by decide)).trans (e.val.trans (regs 5 good))
    exact (t.other j ne).trans ((e.regs j bp ne).trans
      ((upper j good bp).trans ((d.other j ne).trans (regs j good))))
  next bad =>
    have invalid : ¬hugeIndex (R r k 6) < Hybrid.hugePages slot :=
      fun lt => bad (Hybrid.huge_index.mpr ⟨Nat.le_of_not_lt small,lt⟩)
    rw [ite_eq_right invalid] at c
    exact sameRet o c.atEnd first ps top low ((rc 0 (by decide) (by decide)).trans zero) bytes207923

end JobChannel.HTTPS.Agent.Low
