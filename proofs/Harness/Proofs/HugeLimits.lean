import Harness.Proofs.HugeBounds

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

theorem hugeCopyLimit (o : Ordinary r) (h : Here r k root 0x207ade) :
    Put r k root 0x207ae1 6 (R r k 9) ∧ cc (stage r (k+1)) 2 = cc (stage r k) 2 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,edge,e⟩ := plain h.dest 0x207ae1
    (mov_r64_r64_effect_step 0x207ade 0x4c 0xce (by decide) rfl)
    (mov_r64_r64_effect_exact 0x207ade 0x4c 0xce (by decide) rfl)
    h.dest.pc bytes207ade rfl rfl
  refine ⟨put h.bank (Fetched.change edge o e.writes ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result edge o).next o]
    change cc t 2 = _
    rw [cc,cc,show flags t = flags (stage r k) from e.agrees.agree .flags (by simp) rfl]

theorem hugeUnmapClamp (o : Ordinary r) (h : Here r k root 0x207ad1)
    (si : R r k 6 = hugeVaAt i) (dx : R r k 2 = num (0x200000*n))
    (ax : R r k 0 = 0x200000000) (r9 : R r k 9 = hugeVaAt (Hybrid.hugePages slot))
    (bd : i+n ≤ Hybrid.hugePages slot) :
    Walk r k (k+8) root 0x207aec noWrite ∧ R r (k+8) 0 = hugeVaAt i ∧
    R r (k+8) 6 = hugeVaAt (i+n) ∧
    ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 6 → R r (k+8) j = R r k j := by
  have a : Put r k root 0x207ad4 2 (R r k 2 + R r k 6) :=
    put h.bank (hugeAdd o h.dest 0x48 0xf2 (by decide) rfl bytes207ad1)
  obtain ⟨cmp1,h1⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x48 0xc6 (by decide) rfl bytes207ad4
  have b : Keep r (k+1) root 0x207ad7 := keep a.atEnd.bank cmp1
  have c : Put r (k+2) root 0x207adb 0
      (if cc (stage r (k+2)) 7 then R r (k+2) 6 else R r (k+2) 0) :=
    put b.atEnd.bank (hugeCmov o b.atEnd.dest 7 0x48 0xc6 (by decide) rfl bytes207ad7)
  have cap := Hybrid.hugePages_le slot
  have lo := hugeVaNat (i := i) (by omega)
  have start : R r (k+3) 0 = hugeVaAt i := by
    change flags _ = cmpSpec (R r (k+1) 6) (R r (k+1) 0) at h1
    rw [c.val,cc,h1,Channel.cmpSpec_ja,b.regs,b.regs,a.other 0 (by decide),ax,
      a.other 6 (by decide),si]
    split
    · rfl
    · rename_i cond
      simp only [decide_eq_true_eq] at cond
      change ¬ 0x200000000 < _ at cond
      apply BitVec.eq_of_toNat_eq
      change 0x200000000 = _
      unfold hugeVaBase at lo
      omega
  obtain ⟨cmp2,h2⟩ := Channel.cmp64RRStep o c.atEnd.dest 0x4c 0xca (by decide) rfl bytes207adb
  have d : Keep r (k+3) root 0x207ade := keep c.atEnd.bank cmp2
  obtain ⟨e,fe⟩ := hugeCopyLimit o d.atEnd
  have f : Put r (k+5) root 0x207ae5 6
      (if cc (stage r (k+5)) 2 then R r (k+5) 2 else R r (k+5) 6) :=
    put e.atEnd.bank (hugeCmov o e.atEnd.dest 2 0x48 0xf2 (by decide) rfl bytes207ae1)
  have sum : R r (k+3) 2 = hugeVaAt (i+n) := by
    rw [c.other 2 (by decide),b.regs,a.val,si,dx]
    exact hugeVaStep i n
  have high : R r (k+3) 9 = hugeVaAt (Hybrid.hugePages slot) := by
    rw [c.other 9 (by decide),b.regs,a.other 9 (by decide),r9]
  have bound : R r (k+6) 6 = hugeVaAt (i+n) := by
    change flags _ = cmpSpec (R r (k+3) 2) (R r (k+3) 9) at h2
    rw [f.val,fe,cc,h2,condHolds_2,Refine.cmpSpec_CF,e.other 2 (by decide),e.val,
      d.regs,d.regs,sum,high]
    by_cases lt : i+n < Hybrid.hugePages slot
    · rw [decide_eq_true ((hugeVaOrder (Nat.le_trans bd cap) cap).mpr lt),ite_eq_left rfl]
    · rw [show i+n = Hybrid.hugePages slot by omega,ite_self]
  obtain ⟨cmp3,h3⟩ := Channel.cmp64RRStep o f.atEnd.dest 0x48 0xc2 (by decide) rfl bytes207ae5
  have g : Keep r (k+6) root 0x207ae8 := keep f.atEnd.bank cmp3
  have t : Put r (k+7) root 0x207aec 6
      (if cc (stage r (k+7)) 2 then R r (k+7) 9 else R r (k+7) 6) :=
    put g.atEnd.bank (hugeCmov o g.atEnd.dest 2 0x49 0xf1 (by decide) rfl bytes207ae8)
  have base : R r (k+6) 0 = hugeVaAt i := by
    rw [f.other 0 (by decide),e.other 0 (by decide),d.regs,start]
  have lim : R r (k+8) 6 = hugeVaAt (i+n) := by
    change flags _ = cmpSpec (R r (k+6) 2) (R r (k+6) 0) at h3
    have lt : ¬(hugeVaAt (i+n)).toNat < (hugeVaAt i).toNat :=
      fun bad => Nat.not_lt_of_ge (Nat.le_add_right i n)
        ((hugeVaOrder (Nat.le_trans bd cap) (by omega)).mp bad)
    rw [t.val,cc,h3,condHolds_2,Refine.cmpSpec_CF,f.other 2 (by decide),e.other 2 (by decide),
      d.regs,sum,base,decide_eq_false lt,ite_eq_right (by decide),g.regs,bound]
  have tr₁ := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have tr₂ := ((e.trail.trans f.trail).trans g.trail).trans t.trail
  refine ⟨⟨t.atEnd,tr₁.trans tr₂⟩,(t.other 0 (by decide)).trans ((g.regs 0).trans base),lim,
    fun j j0 j2 j6 => ?_⟩
  rw [t.other j j6,g.regs,f.other j j6,e.other j j6,d.regs,c.other j j0,b.regs,a.other j j2]

theorem hugeUnmapTable (o : Ordinary r) (h : Here r k root 0x207aec)
    (r8 : R r k 8 = idx slot) (row : HugeData slot (M r k)) :
    Walk r k (k+8) root 0x207b16 noWrite ∧ R r (k+8) 2 = c6iMetalLayout.slotPml4 slot + 0x23000 ∧
    ∀ j, j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → R r (k+8) j = R r k j := by
  have a : Put r k root 0x207af4 8 (c6iMetalLayout.slotPml4 slot) := by
    rw [←row.slotPml4]
    exact put h.bank (Dispatch.load64Step o h.dest 0x4e (by decide) 0
      (.abs (some 8) 3 0x20d120) (by decide) rfl rfl bytes207aec
      (by change (R r k 8 <<< 3) + 0x20d120 = _; rw [r8]; rfl) row.pml4Read)
  have b : Put r (k+1) root 0x207afb 9 (R r (k+1) 8 + 0x23000) := put a.atEnd.bank
    (Channel.lea64Step o a.atEnd.dest 0x4d (by decide) 1 (.base 8 (.d32 0x23000)) (by decide)
      rfl rfl bytes207af4)
  have c : Put r (k+2) root 0x207afe 10 (R r (k+2) 9) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x4d 0xca (by decide) rfl bytes207afb)
  have d : Put r (k+3) root 0x207b02 10 (R r (k+3) 10 >>> 32) := put c.atEnd.bank
    (Trap.shr64Imm8Step o c.atEnd.dest 0x49 0xea 32 (by decide) rfl rfl bytes207afe).1
  have e : Put r (k+4) root 0x207b0c 2 0xffff800000023000 := put d.atEnd.bank
    (Dispatch.mov64Imm64Step o d.atEnd.dest 0x48 0xba (by decide) (by unfold MovImmOpcode; decide)
      0xffff800000023000 bytes207b02)
  have f : Put r (k+5) root 0x207b0f 2 (R r (k+5) 2 + R r (k+5) 8) :=
    put e.atEnd.bank (hugeAdd o e.atEnd.dest 0x4c 0xc2 (by decide) rfl bytes207b0c)
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o f.atEnd.dest 0x4d 0xd2 (by decide) rfl rfl bytes207b0f
  have g : Keep r (k+6) root 0x207b12 := keep f.atEnd.bank test
  have z : cc (stage r (k+7)) 4 = true := by
    change cc _ 4 = decide (R r (k+6) 10 = 0) at hz
    rw [hz,f.other 10 (by decide),e.other 10 (by decide),d.val,c.val,b.val,a.val,hugeTableLow]
    rfl
  have t : Put r (k+7) root 0x207b16 2
      (if cc (stage r (k+7)) 4 then R r (k+7) 9 else R r (k+7) 2) :=
    put g.atEnd.bank (hugeCmov o g.atEnd.dest 4 0x49 0xd1 (by decide) rfl bytes207b12)
  have first := ((a.trail.trans b.trail).trans c.trail).trans d.trail
  have last := ((e.trail.trans f.trail).trans g.trail).trans t.trail
  refine ⟨⟨t.atEnd,first.trans last⟩,?_,fun j j2 j8 j9 j10 => ?_⟩
  · rw [t.val,z,ite_eq_left rfl,g.regs,f.other 9 (by decide),e.other 9 (by decide),
      d.other 9 (by decide),c.other 9 (by decide),b.val,a.val]
  · rw [t.other j j2,g.regs,f.other j j2,e.other j j2,d.other j j10,c.other j j10,
      b.other j j9,a.other j j8]

theorem hugeUnmapTest (o : Ordinary r) (h : Here r k root 0x207b16)
    (ax : R r k 0 = hugeVaAt i) (si : R r k 6 = hugeVaAt (i+n)) (bd : i+n ≤ 16384) :
    Walk r k (k+3) root (if n = 0 then 0x207b77 else 0x207b21) noWrite ∧
    ∀ j, R r (k+3) j = R r k j := by
  have a : Put r k root 0x207b1c 0 (R r k 0 &&& 0xffffffffffe00000) :=
    put h.bank (Trap.andRaxImm32Step o h.dest 0x48 0xffe00000 (by decide) bytes207b16)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x48 0xf0 (by decide) rfl bytes207b1c
  have b : Keep r (k+1) root 0x207b1f := keep a.atEnd.bank cmp
  have same : R r (k+1) 0 = R r k 0 := by rw [a.val,ax,hugeVaMask (by omega)]
  change flags _ = cmpSpec (R r (k+1) 0) (R r (k+1) 6) at hf
  rw [same,ax,a.other 6 (by decide),si] at hf
  have c : Keep r (k+2) root (if n = 0 then 0x207b77 else 0x207b21) := by
    have flag : cc (stage r (k+2)) 3 = decide (n = 0) := by
      rw [geFlag hf,Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
        hugeVaOrder (by omega) bd]
      omega
    have edge := keep b.atEnd.bank (cond8 o b.atEnd.dest 3 0x56 _ flag bytes207b1f (by decide))
    by_cases zero : n = 0
    · rw [ite_eq_left zero]; rw [decide_eq_true zero] at edge; exact edge
    · rw [ite_eq_right zero]; rw [decide_eq_false zero] at edge; exact edge
  refine ⟨⟨c.atEnd,(a.trail.trans b.trail).trans c.trail⟩,fun j => ?_⟩
  rw [c.regs,b.regs]
  by_cases eq : j = 0
  · subst j; exact same
  · exact a.other j eq

end VmClock
end JobChannel.HTTPS.Agent.Low
