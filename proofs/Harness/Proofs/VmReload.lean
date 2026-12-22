import Harness.Proofs.VmMutate
import Harness.Proofs.VmBreak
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

private theorem subCX (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x29,0xc1]) :
    Changed r k root (p+3) 1 (reg (stage r k) 1 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x48 0xc1 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x48 0xc1 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem productCX (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x69,0xc1,0x09,0xee,0x23,0xb8]) :
    Changed r k root (p+6) 0 ((BitVec.ofInt 32 ((lo (stage r k) 1).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+6)
    (imul_r32_r32_imm32_effect_step p 0xc1 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact p 0xc1 rfl 0xb823ee09)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem compareSlot (o : Ordinary r) (h : Here r k root 0x205604) :
    Cmp r k root 0x20560a (decide (D r k 0x20d1f0 32 = (R r k 0).setWidth 32)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0x7be6)
  have eq : am.addr (stage r k) 0x20560a = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x20560a) 32 = D r k 0x20d1f0 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x20560a
    (cmp_m32_r32_effect_step_data 0x205604 0 am (by decide) rfl rfl)
    (cmp_m32_r32_effect_exact_data 0x205604 0 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes205604) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k 0x20d1f0 32 = (R r k 0).setWidth 32)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x20560a) 32) (y := (R r k 0).setWidth 32) e.flags

theorem slotNumber (o : Ordinary r) (h : Here r k root p)
    (di : R r k 7 = proc slot)
    (b0 : Slice p [0xb8,0x10,0xd2,0x20,0])
    (b1 : Slice (p+5) [0x48,0x89,0xf9])
    (b2 : Slice (p+5+3) [0x48,0x29,0xc1])
    (b3 : Slice (p+5+3+3) [0x48,0xc1,0xe9,4])
    (b4 : Slice (p+5+3+3+4) [0x69,0xc1,9,0xee,0x23,0xb8]) :
    Walk r k (k+5) root (p+5+3+3+4+6) noWrite ∧ R r (k+5) 0 = idx slot ∧
    ∀ j, j ≠ 0 → j ≠ 1 → R r (k+5) j = R r k j := by
  have a : Put r k root (p+5) 0 0x20d210 := put h.bank
    (Channel.mov32Imm32Step o h.dest 0xb8 (by unfold MovImmOpcode; decide) 0x20d210 b0)
  have b : Put r (k+1) root (p+5+3) 1 (R r (k+1) 7) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xf9 (by decide) rfl b1)
  have c := put b.atEnd.bank (subCX o b.atEnd.dest b2)
  have d : Put r (k+3) root (p+5+3+3+4) 1 (R r (k+3) 1 >>> 4) := put c.atEnd.bank
    (Trap.shr64Imm8Step o c.atEnd.dest 0x48 0xe9 4 (by decide) rfl rfl b3).1
  have e := put d.atEnd.bank (productCX o d.atEnd.dest b4)
  refine ⟨⟨e.atEnd,(((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail⟩,
    ?_,fun j x y => ?_⟩
  · rw [e.val]
    change BitVec.setWidth 64 (BitVec.ofInt 32 (((R r (k+4) 1).setWidth 32).toInt *
      (0xb823ee09#32).toInt)) = _
    have cv : R r (k+3) 1 = R r (k+2) 1 - R r (k+2) 0 := c.val
    rw [d.val,cv,b.val,b.other 0 (by decide),a.val,a.other 7 (by decide),di]
    exact Transfer.recover slot
  · rw [e.other j x,d.other j y,c.other j y,b.other j y,a.other j x]

private theorem restorePair {bx bp : Word} (o : Ordinary r) (h : Here r k root p)
    (ptr : R r k 4 = down sp 16) (ws : Words (M r k) (down sp 16) [bx,bp,ret])
    (b0 : Slice p [0x5b]) (b1 : Slice (p+1) [0x5d]) :
    Walk r k (k+2) root (p+1+1) noWrite ∧ R r (k+2) 4 = sp ∧
    R r (k+2) 3 = bx ∧ R r (k+2) 5 = bp ∧ R r (k+2) 7 = R r k 7 ∧
    Contains (M r (k+2)) sp ret ∧
    ∀ j : BitVec 5, 12 ≤ j.toNat → R r (k+2) j = R r k j := by
  have a : Popped r k root (p+1) (down sp 16) 3 bx :=
    pop o h.dest ptr ws.first 0x5b (by unfold PopOpcode; decide) (by decide) b0
  have s := sameWalk h.bank a.toNext
  have w1 := ws.shift a.below
  have b : Popped r (k+1) root (p+1+1) (down sp 16 + 8) 5 bp :=
    pop o s.atEnd.dest a.ptr w1.first 0x5d (by unfold PopOpcode; decide) (by decide) b1
  have t := sameWalk s.atEnd.bank b.toNext
  have eq : down sp 16 + 8 + 8 = sp := by
    rw [BitVec.add_assoc,show (8:Word)+8=16 from by decide]; exact BitVec.sub_add_cancel _ _
  have w2 := w1.shift b.below
  rw [eq] at w2
  exact ⟨⟨t.atEnd,s.trail.trans t.trail⟩,b.ptr.trans eq,
    (b.regs 3 (by decide) (by decide)).trans a.val,b.val,
    (b.regs 7 (by decide) (by decide)).trans (a.regs 7 (by decide) (by decide)),w2.first,
    fun j hj => (b.regs j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide))).trans (a.regs j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)))⟩

def ReloadReady (r : KernelRun) := ∀ {j b}, Here r j b 0x2074ec → ControlOK (stage r j)
def activeSlot (mem : Ram) (s : Fin 16) := memLoad mem 0x20d1f0 32 = key (some s)
instance (mem : Ram) (s : Fin 16) : Decidable (activeSlot mem s) := by
  unfold activeSlot; infer_instance

theorem unmapTail {bx bp : Word} (o : Ordinary r) (hw : ReloadReady r)
    (h : Here r k root 0x2055ef) (di : R r k 7 = proc slot)
    (slotRoot : D r k (field slot 728) 64 = c6iMetalLayout.slotPml4 slot)
    (ptr : R r k 4 = down sp 16) (ws : Words (M r k) (down sp 16) [bx,bp,ret])
    (low : ret.toNat < 2^32) :
    ∃ l, Walk r k l (if activeSlot (M r k) slot then c6iMetalLayout.slotPml4 slot else root) ret noWrite ∧
      R r l 4 = sp + 8 ∧ R r l 3 = bx ∧ R r l 5 = bp ∧
      (∀ j : BitVec 5, 12 ≤ j.toNat → R r l j = R r k j) ∧
      (activeSlot (M r k) slot → Here r (k+11) root 0x2074ec ∧ R r (k+11) 7 = c6iMetalLayout.slotPml4 slot) ∧
      (activeSlot (M r k) slot → k+11+2 = l) := by
  obtain ⟨a,ax,reg⟩ := slotNumber o h di bytes2055ef bytes2055f4 bytes2055f7 bytes2055fa bytes2055fe
  have b := compareSlot o a.atEnd
  have same : D r (k+5) 0x20d1f0 32 = D r k 0x20d1f0 32 :=
    a.trail.read _ _ (by decide) (fun _ _ z => z)
  have fl : cc (stage r (k+6)) 5 = !(decide (activeSlot (M r k) slot)) := by
    rw [neBit,b.zero,ax,keyLow,same]; rfl
  have tr := a.trail.trans b.trail
  have ps : R r (k+6) 4 = down sp 16 := by rw [b.regs,reg 4 (by decide) (by decide),ptr]
  by_cases cur : activeSlot (M r k) slot
  · rw [ite_eq_left cur]
    have c : Keep r (k+6) root 0x20560c := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 5 0x0e false (by rw [fl,decide_eq_true cur]; rfl) bytes20560a (by decide))
    have addr : R r (k+7) 7 + 728 = field slot 728 := by
      rw [c.regs,b.regs,reg 7 (by decide) (by decide),di]
      exact (layoutPinned slot).2.2.2.2.2.2.1
    have d : Put r (k+7) root 0x205613 7 (D r (k+7) (field slot 728) 64) := put c.atEnd.bank
      (Dispatch.load64Step o c.atEnd.dest 0x48 (by decide) 7 (.base 7 (.d32 728)) (by decide)
        rfl rfl bytes20560c addr (readField slot c.atEnd.bank (by decide)))
    have before := tr.trans c.trail
    have branch := before.trans d.trail
    obtain ⟨e,p',bx',bp',arg,top,upper⟩ := restorePair o d.atEnd (by rw [d.other 4 (by decide),c.regs,ps])
      (ws.above (Above.plain branch.below)) bytes205613 bytes205614
    have f : Keep r (k+10) root 0x2074ec := keep e.atEnd.bank
      (jump32 o e.atEnd.dest 0x1ed2 bytes205615 (by decide))
    have arg' : R r (k+11) 7 = c6iMetalLayout.slotPml4 slot := by
      have := fieldNat slot (j := 728) (by decide)
      rw [f.regs,arg,d.val,before.read _ _ (by omega) (fun _ _ z => z),slotRoot]
    have t := arch_write_cr3 o f.atEnd (hw f.atEnd) arg' (.inr ⟨slot,rfl⟩)
      ((f.regs 4).trans p') (top.move f.trail.below) low
    refine ⟨_,⟨t.atEnd,((branch.trans e.trail).trans f.trail).trans t.trail⟩,t.ptr,?_,?_,?_,fun _ => ⟨f.atEnd,arg'⟩,fun _ => rfl⟩
    · rw [t.regs 3 (by decide),f.regs,bx']
    · rw [t.regs 5 (by decide),f.regs,bp']
    · intro j hj
      rw [t.regs j (by intro he; subst j; exact absurd hj (by decide)),f.regs,upper j hj,d.other j (by intro he; subst j; exact absurd hj (by decide)),c.regs,b.regs,reg j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide))]
  · rw [ite_eq_right cur]
    have c : Keep r (k+6) root 0x20561a := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 5 0x0e true (by rw [fl,decide_eq_false cur]; rfl) bytes20560a (by decide))
    have branch := tr.trans c.trail
    obtain ⟨d,p',bx',bp',_,top,upper⟩ := restorePair o c.atEnd ((c.regs 4).trans ps)
      (ws.above (Above.plain branch.below)) bytes20561a bytes20561b
    have t := returning o d.atEnd p' top low bytes20561c
    refine ⟨_,⟨t.atEnd,(branch.trans d.trail).trans t.trail⟩,t.val,
      (t.other 3 (by decide)).trans bx',(t.other 5 (by decide)).trans bp',?_,fun ok => False.elim (cur ok),fun ok => False.elim (cur ok)⟩
    intro j hj
    rw [t.other j (by intro he; subst j; exact absurd hj (by decide)),upper j hj,c.regs,b.regs,reg j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide))]

end VmClock
end JobChannel.HTTPS.Agent.Low
