import Harness.Proofs.HugeUnmapBody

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
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

private theorem compareHugeSlot (o : Ordinary r) (h : Here r k root 0x207b77) :
    Cmp r k root 0x207b7d (decide (D r k 0x20d1f0 32 = (R r k 1).setWidth 32)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0x5673)
  have eq : am.addr (stage r k) 0x207b7d = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x207b7d) 32 = D r k 0x20d1f0 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x207b7d
    (cmp_m32_r32_effect_step_data 0x207b77 1 am (by decide) rfl rfl)
    (cmp_m32_r32_effect_exact_data 0x207b77 1 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes207b77) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k 0x20d1f0 32 = (R r k 1).setWidth 32)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x207b7d) 32) (y := (R r k 1).setWidth 32) e.flags

theorem sameHugeRoot (tr : Trail r k l (hugeUnmapMask slot i n sp)) (bd : i+n ≤ Hybrid.hugePages slot) :
    D r l (field slot 728) 64 = D r k (field slot 728) 64 ∧
    (activeSlot (M r l) slot ↔ activeSlot (M r k) slot) := by
  have cr := fieldNat slot (j := 728) (by decide)
  have cn := fieldNat slot (j := 760) (by decide)
  have skip (y : Nat) (hy : y < (field slot 760).toNat) : ¬hugeUnmapMask slot i n sp y := by
    rintro (s|t)
    · unfold localStack at s; omega
    · have := hugeTouchedBounds slot bd t
      unfold area at this
      omega
  have eq : D r l 0x20d1f0 32 = D r k 0x20d1f0 32 :=
    tr.read _ _ (by decide) (by
      intro y hy
      change 0x20d1f0 ≤ y ∧ y < 0x20d1f0 + 4 at hy
      exact skip y (by omega))
  refine ⟨tr.read _ _ (by omega) (fun y hy => skip y (by unfold area at hy; omega)),?_⟩
  unfold activeSlot
  unfold D at eq
  rw [eq]

end VmClock
open VmClock

theorem user_unmap_huge_range (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x207a70) (ptr : R r k 4 = sp) (room : Room sp 8)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (di : R r k 7 = proc slot) (si : R r k 6 = hugeVaAt i) (dx : R r k 2 = num (0x200000*n))
    (data : HugeUnmapData r k slot i n) :
    ∃ l, Walk r k l (afterRoot (M r k) slot root) ret (hugeUnmapMask slot i n sp) ∧
      R r l 4 = sp + 8 ∧ R r l 3 = R r k 3 ∧ R r l 5 = R r k 5 ∧
      HugeUnmapResult r k l slot i n ∧
      (∀ j : BitVec 5, 12 ≤ j.toNat → R r l j = R r k j) ∧
      (activeSlot (M r k) slot → ∃ j, k ≤ j ∧ j + 2 = l ∧ Here r j root 0x2074ec ∧
        R r j 7 = c6iMetalLayout.slotPml4 slot) := by
  obtain ⟨m,body,u,res⟩ := hugeUnmapBody o base h ptr room di si dx data
  obtain ⟨cr,current⟩ := sameHugeRoot body.trail data.bd
  have stk : Contains (M r m) sp ret := by
    apply top.above (Nat.le_refl _)
    intro x ge hi
    apply body.trail.byte x (.inl hi)
    rintro (localHit|hit)
    · exact Nat.not_lt_of_ge ge localHit.2
    have := hugeTouchedBounds slot data.bd hit
    have field := fieldNat slot (j := 760) (by decide)
    have bot := room.lo
    unfold area at *
    omega
  have a := VmClock.compareHugeSlot o body.atEnd
  have fl : cc (stage r (m+1)) 5 = !(decide (activeSlot (M r m) slot)) := by
    rw [neBit,a.zero,u.cx,keyLow]
    rfl
  unfold afterRoot
  by_cases cur : activeSlot (M r k) slot
  · rw [ite_eq_left cur]
    have b : Keep r (m+1) root 0x207b7f := keep a.atEnd.bank
      (cond8 o a.atEnd.dest 5 0x0c false (by rw [fl,decide_eq_true (current.mpr cur)]; rfl)
        bytes207b7d (by decide))
    have addr : R r (m+2) 7 + 728 = field slot 728 := by
      rw [b.regs,a.regs,u.di]
      exact (layoutPinned slot).2.2.2.2.2.2.1
    have c : Put r (m+2) root 0x207b86 7 (D r (m+2) (field slot 728) 64) := put b.atEnd.bank
      (Dispatch.load64Step o b.atEnd.dest 0x48 (by decide) 7 (.base 7 (.d32 728)) (by decide)
        rfl rfl bytes207b7f addr (readField slot b.atEnd.bank (by decide)))
    have d : Keep r (m+3) root 0x2074ec := keep c.atEnd.bank
      (jump32 o c.atEnd.dest 0xfffff961 bytes207b86 (by decide))
    have pre := a.trail.trans b.trail
    have tr := (pre.trans c.trail).trans d.trail
    have arg : R r (m+4) 7 = c6iMetalLayout.slotPml4 slot := by
      have := fieldNat slot (j := 728) (by decide)
      rw [d.regs,c.val,pre.read _ _ (by omega) (fun _ _ z => z),cr,data.root]
    have ps : R r (m+4) 4 = sp := by rw [d.regs,c.other 4 (by decide),b.regs,a.regs,u.ptr]
    have t := arch_write_cr3 o d.atEnd (hw d.atEnd) arg (.inr ⟨slot,rfl⟩) ps (stk.move tr.below) low
    have tailTr := tr.trans t.trail
    refine ⟨_,⟨t.atEnd,body.trail.after tailTr⟩,t.ptr,?_,?_,res.after tailTr data.bd,?_,?_⟩
    · rw [t.regs 3 (by decide),d.regs,c.other 3 (by decide),b.regs,a.regs,u.bx]
    · rw [t.regs 5 (by decide),d.regs,c.other 5 (by decide),b.regs,a.regs,u.bp]
    · intro j hj
      rw [t.regs j (by intro he; subst j; exact absurd hj (by decide)),d.regs,
        c.other j (by intro he; subst j; exact absurd hj (by decide)),b.regs,a.regs,u.upper j hj]
    · intro _
      have := body.trail.order
      exact ⟨m+4,by omega,rfl,d.atEnd,arg⟩
  · rw [ite_eq_right cur]
    have inactive : ¬activeSlot (M r m) slot := fun x => cur (current.mp x)
    have b : Keep r (m+1) root 0x207b8b := keep a.atEnd.bank
      (cond8 o a.atEnd.dest 5 0x0c true (by rw [fl,decide_eq_false inactive]; rfl)
        bytes207b7d (by decide))
    have tr := a.trail.trans b.trail
    have t := returning o b.atEnd ((b.regs 4).trans ((a.regs 4).trans u.ptr))
      (stk.move tr.below) low bytes207b8b
    have tailTr := tr.trans t.trail
    refine ⟨_,⟨t.atEnd,body.trail.after tailTr⟩,t.val,?_,?_,res.after tailTr data.bd,?_,
      fun x => False.elim (cur x)⟩
    · rw [t.other 3 (by decide),b.regs,a.regs,u.bx]
    · rw [t.other 5 (by decide),b.regs,a.regs,u.bp]
    · intro j hj
      rw [t.other j (by intro he; subst j; exact absurd hj (by decide)),b.regs,a.regs,u.upper j hj]

end JobChannel.HTTPS.Agent.Low
