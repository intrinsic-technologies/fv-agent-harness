import Harness.Proofs.VmLoopOps

noncomputable section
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

structure URegs (r : KernelRun) (k : Nat) (s : Fin 16) (sp lim : Word) (i anchor : Nat) : Prop where
  di : R r k 7 = proc s
  dx : R r k 2 = idx s
  si : R r k 6 = 0xffffffff00000000
  ax : R r k 0 = vaAt i
  cx : R r k 1 = lim
  ptr : R r k 4 = sp
  upper : ∀ j : BitVec 5, 12 ≤ j.toNat → R r k j = R r anchor j

variable {lim : Word} {anchor : Nat}

theorem URegs.move (u : URegs r k slot sp lim i anchor)
    (eq : ∀ j, j ≠ 3 → j ≠ 9 → j ≠ 10 → j ≠ 11 → R r l j = R r k j) :
    URegs r l slot sp lim i anchor :=
  ⟨(eq 7 (by decide) (by decide) (by decide) (by decide)).trans u.di,
    (eq 2 (by decide) (by decide) (by decide) (by decide)).trans u.dx,
    (eq 6 (by decide) (by decide) (by decide) (by decide)).trans u.si,
    (eq 0 (by decide) (by decide) (by decide) (by decide)).trans u.ax,
    (eq 1 (by decide) (by decide) (by decide) (by decide)).trans u.cx,
    (eq 4 (by decide) (by decide) (by decide) (by decide)).trans u.ptr,
    fun j hj => (eq j (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide)) (by intro he; subst j; exact absurd hj (by decide))).trans (u.upper j hj)⟩

def absent (m : Ram) (s : Fin 16) (i : Nat) := memLoad m (pteAt s i) 8 &&& 1 = 0
instance (m : Ram) (s : Fin 16) (i : Nat) : Decidable (absent m s i) := by
  unfold absent; infer_instance

theorem movePte {A : Nat → Prop} (tr : Trail r k l A) (lt : i < 16384)
    (rd : Backed (M r k) (pteAt slot i) 8) (miss : ∀ y, area (pteAt slot i) 8 y → ¬ A y) :
    Backed (M r l) (pteAt slot i) 8 ∧
      (absent (M r l) slot i ↔ absent (M r k) slot i) := by
  have far := (leafAddress slot (Nat.lt_trans lt (by decide)) (pteAt slot i) rfl).2
  have eq (j : Nat) (hj : j < 8) :
      (M r l)[pteAt slot i + num j]? = (M r k)[pteAt slot i + num j]? := by
    apply tr.byte _ (.inr (far j hj))
    apply miss
    unfold area
    rw [show (pteAt slot i + num j).toNat = _ from rd.addr hj]
    omega
  refine ⟨⟨rd.lo,rd.hi,?_⟩,?_⟩
  · intro j hj
    exact (eq j hj).symm ▸ rd.live j hj
  · have same : D r l (pteAt slot i) 8 = D r k (pteAt slot i) 8 :=
      loadEq _ _ (fun j hj => eq j (by omega))
    unfold absent
    unfold D at same
    rw [same]

theorem unmapProbe (o : Ordinary r) (h : Here r k root 0x20559b)
    (u : URegs r k slot sp lim i anchor) (lt : i < 16384) (row : Transfer.Row slot (M r k))
    (rd : Backed (M r k) (pteAt slot i) 8) :
    Walk r k (k+15) root 0x2055d8 noWrite ∧ URegs r (k+15) slot sp lim i anchor ∧
    R r (k+15) 9 = vaAt i + 0xffffffff00000000 ∧ R r (k+15) 10 = Transfer.ptBase slot ∧
    cc (stage r (k+15)) 4 = decide (absent (M r k) slot i) := by
  have va := vaOffset i lt
  have a : Put r k root 0x20559e 9 (R r k 0) := put h.bank
    (Channel.mov64RRStep o h.dest 0x49 0xc1 (by decide) rfl bytes20559b)
  have b : Put r (k+1) root 0x2055a2 9 (R r (k+1) 9 >>> 26) := put a.atEnd.bank
    (Trap.shr64Imm8Step o a.atEnd.dest 0x49 0xe9 26 (by decide) rfl rfl bytes20559e).1
  obtain ⟨cmp,hf⟩ := Dispatch.cmp64Imm8Step o b.atEnd.dest 0x49 0xf9 64 (by decide) rfl rfl bytes2055a2
  have c : Keep r (k+2) root 0x2055a6 := keep b.atEnd.bank cmp
  have ne : cc (stage r (k+3)) 5 = false := by
    change flags _ = cmpSpec (R r (k+2) 9) (64 : Word) at hf
    rw [b.val,a.val,u.ax,va.1] at hf
    rw [diffFlag hf]; decide
  have d : Keep r (k+3) root 0x2055a8 := keep c.atEnd.bank
    (cond8 o c.atEnd.dest 5 0xe8 false ne bytes2055a6 (by decide))
  have e : Put r (k+4) root 0x2055ac 9 (R r (k+4) 0 + (R r (k+4) 6 <<< 0) + 0) := put d.atEnd.bank
    (Channel.lea64Step o d.atEnd.dest 0x4c (by decide) 1 (.sib 0 (some 6) 0 .none)
      (by decide) rfl rfl bytes2055a8)
  have tr₁ := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  have r9 : R r (k+5) 9 = vaAt i + 0xffffffff00000000 := by
    rw [e.val,d.regs,c.regs,b.other 0 (by decide),a.other 0 (by decide),u.ax,d.regs,c.regs,
      b.other 6 (by decide),a.other 6 (by decide),u.si]
    simp
  have table := row.preserve (mem' := M r (k+5)) (fun x hx => tr₁.below x (by omega))
  have f : Put r (k+5) root 0x2055b4 10 (c6iMetalLayout.slotPml4 slot) := by
    rw [←table.slotPml4]
    exact put e.atEnd.bank (Dispatch.load64Step o e.atEnd.dest 0x4c (by decide) 2
      (.abs (some 2) 3 0x20d120) (by decide) rfl rfl bytes2055ac (by
        change (R r (k+5) 2 <<< 3) + 0x20d120 = _
        rw [e.other 2 (by decide),d.regs,c.regs,b.other 2 (by decide),a.other 2 (by decide),u.dx]; rfl)
      table.pml4Read)
  have g : Put r (k+6) root 0x2055bb 11 (R r (k+6) 10 + 0x3000) := put f.atEnd.bank
    (Channel.lea64Step o f.atEnd.dest 0x4d (by decide) 3 (.base 10 (.d32 0x3000)) (by decide)
      rfl rfl bytes2055b4)
  have m : Put r (k+7) root 0x2055be 3 (R r (k+7) 11) := put g.atEnd.bank
    (Channel.mov64RRStep o g.atEnd.dest 0x4c 0xdb (by decide) rfl bytes2055bb)
  have n : Put r (k+8) root 0x2055c2 3 (R r (k+8) 3 >>> 32) := put m.atEnd.bank
    (Trap.shr64Imm8Step o m.atEnd.dest 0x48 0xeb 32 (by decide) rfl rfl bytes2055be).1
  have p := op2055c2 o n.atEnd
  obtain ⟨test,hz,_⟩ := Channel.test64SelfStep o p.atEnd.dest 0x48 0xdb (by decide) rfl rfl bytes2055c5
  have q : Keep r (k+10) root 0x2055c8 := keep p.atEnd.bank test
  have z : cc (stage r (k+11)) 4 = true := by
    change cc _ 4 = decide (R r (k+10) 3 = 0) at hz
    rw [hz,p.other 3 (by decide),n.val,m.val,g.val,f.val,
      show (c6iMetalLayout.slotPml4 slot + 0x3000) >>> 32 = 0 from Transfer.ptLow slot]
    rfl
  have t := op2055c8 o q.atEnd
  have v : Put r (k+12) root 0x2055cf 11 (R r (k+12) 9) := put t.atEnd.bank
    (Channel.mov64RRStep o t.atEnd.dest 0x4d 0xcb (by decide) rfl bytes2055cc)
  have x : Put r (k+13) root 0x2055d3 11 (R r (k+13) 11 >>> 9) := put v.atEnd.bank
    (Trap.shr64Imm8Step o v.atEnd.dest 0x49 0xeb 9 (by decide) rfl rfl bytes2055cf).1
  have tr₂ := ((((((((tr₁.trans f.trail).trans g.trail).trans m.trail).trans n.trail).trans p.trail).trans
    q.trail).trans t.trail).trans v.trail).trans x.trail
  have mid : R r (k+12) 9 = vaAt i + 0xffffffff00000000 := by
    rw [t.other 9 (by decide),q.regs,p.other 9 (by decide),n.other 9 (by decide),m.other 9 (by decide),
      g.other 9 (by decide),f.other 9 (by decide),r9]
  have r10 : R r (k+14) 10 = Transfer.ptBase slot := by
    rw [x.other 10 (by decide),v.other 10 (by decide),t.val,z,ite_eq_left rfl,q.regs,p.other 11 (by decide),
      n.other 11 (by decide),m.other 11 (by decide),g.val,f.val]; rfl
  have addr : R r (k+14) 10 + (R r (k+14) 11 <<< 0) + 0 = pteAt slot i := by
    rw [r10,x.val,v.val,mid,va.2.1]
    simp [pteAt]
  obtain ⟨rd',same⟩ := movePte tr₂ lt rd (fun _ _ z => z)
  have oneByte : Backed (M r (k+14)) (pteAt slot i) 1 :=
    ⟨rd'.lo,by have := rd'.hi; omega,fun j hj => rd'.live j (by omega)⟩
  obtain ⟨check,flag⟩ := Channel.testMem8Imm8RexStep o x.atEnd.dest 0x43 (by decide)
    (.sib 10 (some 11) 0 .none) (by decide) rfl rfl 1 bytes2055d3 addr oneByte
  have y : Keep r (k+14) root 0x2055d8 := keep x.atEnd.bank check
  refine ⟨⟨y.atEnd,tr₂.trans y.trail⟩,u.move ?_,?_,(y.regs 10).trans r10,?_⟩
  · intro j j3 j9 j10 j11
    rw [y.regs,x.other j j11,v.other j j11,t.other j j10,q.regs,p.other j j10,n.other j j3,
      m.other j j3,g.other j j11,f.other j j10,e.other j j9,d.regs,c.regs,b.other j j9,a.other j j9]
  · rw [y.regs,x.other 9 (by decide),v.other 9 (by decide),mid]
  · change cc (stage r (k+15)) 4 = decide (absent (M r (k+14)) slot i) at flag
    rw [flag,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact same

theorem sameHighWord {A : Nat → Prop} (tr : Trail r k l A)
    (lt : i < 16384) (s : Fin 16) (off : ∀ y, area (pteAt s i) 8 y → ¬ A y) :
    D r l (pteAt s i) 64 = D r k (pteAt s i) 64 := by
  apply loadEq
  intro j hj
  have far := (leafAddress s (Nat.lt_trans lt (by decide)) (pteAt s i) rfl).2
  apply tr.byte _ (.inr (far j hj))
  apply off
  have := pteNat s lt
  unfold area
  rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

def mappedCount (r : KernelRun) (k : Nat) (s : Fin 16) := D r k (field s 760) 64

theorem countRead (tr : Trail r k l noWrite) (s : Fin 16) : mappedCount r l s = mappedCount r k s := by
  have := fieldNat s (j := 760) (by decide)
  exact tr.read _ _ (by omega) (fun _ _ e => e)

structure Removal (r : KernelRun) (k l : Nat) (s : Fin 16) (i : Nat) : Prop where
  trail : Trail r k l (pairMask s (pteAt s i))
  pages : mappedCount r l s =
    if absent (M r k) s i then mappedCount r k s else mappedCount r k s - 1
  entry : D r l (pteAt s i) 64 =
    if absent (M r k) s i then D r k (pteAt s i) 64 else 0
  skip : absent (M r k) s i → Trail r k l noWrite
  rd : Backed (M r l) (pteAt s i) 8

theorem unmapOne (o : Ordinary r) (h : Here r k root 0x20559b)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (u : URegs r k slot sp lim i anchor) (lt : i < 16384) (row : Transfer.Row slot (M r k))
    (rd : Backed (M r k) (pteAt slot i) 8) :
    ∃ l, Here r l root 0x205590 ∧ URegs r l slot sp lim i anchor ∧
      kernelPaths slot (M r l) ∧ Removal r k l slot i := by
  obtain ⟨a,regs,r9,r10,hz⟩ := unmapProbe o h u lt row rd
  by_cases miss : absent (M r k) slot i
  · have b : Keep r (k+15) root 0x205590 := keep a.atEnd.bank
      (cond8 o a.atEnd.dest 4 0xb6 true (hz.trans (decide_eq_true miss)) bytes2055d8 (by decide))
    have tr := a.trail.trans b.trail
    refine ⟨_,b.atEnd,regs.move (fun j _ _ _ _ => b.regs j),kernelPathsOfTrail paths tr (fun _ e => False.elim e),
      tr.widen (fun _ e => False.elim e),?_,?_,(fun _ => tr),(movePte tr lt rd (fun _ _ e => e)).1⟩
    · rw [ite_eq_left miss,countRead tr]
    · rw [ite_eq_left miss,sameHighWord tr lt slot (fun _ _ e => e)]
  have b : Keep r (k+15) root 0x2055da := keep a.atEnd.bank
    (cond8 o a.atEnd.dest 4 0xb6 false (hz.trans (decide_eq_false miss)) bytes2055d8 (by decide))
  have c : Put r (k+16) root 0x2055de 9 (R r (k+16) 9 >>> 12) := put b.atEnd.bank
    (Trap.shr64Imm8Step o b.atEnd.dest 0x49 0xe9 12 (by decide) rfl rfl bytes2055da).1
  have pre := (a.trail.trans b.trail).trans c.trail
  have tab := kernelPathsOfTrail paths pre (fun _ e => False.elim e)
  have rd' := (movePte pre lt rd (fun _ _ e => e)).1
  have va := vaOffset i lt
  have addr : R r (k+17) 10 + (R r (k+17) 9 <<< 3) + 0 = pteAt slot i := by
    rw [c.other 10 (by decide),b.regs,r10,c.val,b.regs,r9,va.2.2.1,va.2.2.2]
    exact BitVec.add_zero _
  have d := unmapCommit o c.atEnd base tab lt rfl addr rd'
    (by rw [c.other 7 (by decide),b.regs,regs.di])
  have e : Keep r (k+19) root 0x205590 := keep d.atEnd.bank
    (jump8 o d.atEnd.dest 0xa1 bytes2055ed (by decide))
  refine ⟨_,e.atEnd,regs.move ?_,kernelPathsOfTrail d.paths e.trail (fun _ z => False.elim z),
    (pre.before d.trail).after e.trail,?_,?_,(fun z => False.elim (miss z)),(movePte e.trail lt d.rd (fun _ _ z => z)).1⟩
  · intro j _ j9 _ _
    rw [e.regs,d.regs,c.other j j9,b.regs]
  · rw [ite_eq_right miss,countRead e.trail]
    exact d.pages.trans (congrArg (· - 1) (countRead pre slot))
  · rw [ite_eq_right miss,sameHighWord e.trail lt slot (fun _ _ z => z)]; exact d.entry

theorem unmapAdvance (o : Ordinary r) (h : Here r k root 0x205590)
    (u : URegs r k slot sp lim i anchor) :
    Walk r k (k+3) root (if (vaAt (i+1)).toNat < lim.toNat then 0x20559b else 0x2055ef) noWrite ∧
    URegs r (k+3) slot sp lim (i+1) anchor := by
  have a := op205590 o h
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x48 0xc8 (by decide) rfl bytes205596
  have b : Keep r (k+1) root 0x205599 := keep a.atEnd.bank cmp
  change flags _ = cmpSpec (R r (k+1) 0) (R r (k+1) 1) at hf
  rw [a.val,u.ax,vaStep,a.other 1 (by decide),u.cx] at hf
  have c : Keep r (k+2) root (if (vaAt (i+1)).toNat < lim.toNat then 0x20559b else 0x2055ef) := by
    have s := keep b.atEnd.bank (cond8 o b.atEnd.dest 3 0x54 _ (geFlag hf) bytes205599 (by decide))
    by_cases lt : (vaAt (i+1)).toNat < lim.toNat
    · rw [ite_eq_left lt]
      rw [decide_eq_true lt] at s
      exact s
    · rw [ite_eq_right lt]
      rw [decide_eq_false lt] at s
      exact s
  have eq (j : BitVec 5) (ne : j ≠ 0) : R r (k+3) j = R r k j := by
    rw [c.regs,b.regs,a.other j ne]
  refine ⟨⟨c.atEnd,(a.trail.trans b.trail).trans c.trail⟩,(eq 7 (by decide)).trans u.di,
    (eq 2 (by decide)).trans u.dx,(eq 6 (by decide)).trans u.si,?_,
    (eq 1 (by decide)).trans u.cx,(eq 4 (by decide)).trans u.ptr,
    fun j hj => (eq j (by intro he; subst j; exact absurd hj (by decide))).trans (u.upper j hj)⟩
  rw [c.regs,b.regs,a.val,u.ax,vaStep]

end VmClock
end JobChannel.HTTPS.Agent.Low
