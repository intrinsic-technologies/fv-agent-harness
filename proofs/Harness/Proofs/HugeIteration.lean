import Harness.Proofs.HugeOffsets
import Harness.Proofs.HugeTable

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

theorem op207b40 (o : Ordinary r) (h : Here r k root 0x207b40) :
    Put r k root 0x207b46 0 (R r k 0 + 0x200000) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h.dest 0x207b46
    (add_rax_imm32_effect_step 0x207b40 0x48 0x200000 (by decide))
    (add_rax_imm32_effect_exact 0x207b40 0x48 0x200000 (by decide))
    h.dest.pc bytes207b40 rfl rfl
  refine put h.bank (Fetched.change edge o e.writes ?_)
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

structure HugeURegs (r : KernelRun) (k : Nat) (s : Fin 16) (sp lim : Word) (i anchor : Nat) : Prop where
  di : R r k 7 = proc s
  dx : R r k 2 = c6iMetalLayout.slotPml4 s + 0x23000
  si : R r k 6 = lim
  ax : R r k 0 = hugeVaAt i
  cx : R r k 1 = idx s
  ptr : R r k 4 = sp
  r8 : R r k 8 = 0xfffffffe00000000
  bx : R r k 3 = R r anchor 3
  upper : ∀ j : BitVec 5, 12 ≤ j.toNat → R r k j = R r anchor j

variable {lim : Word} {anchor : Nat}

theorem HugeURegs.move (u : HugeURegs r k slot sp lim i anchor)
    (eq : ∀ j, j ≠ 9 → j ≠ 10 → R r l j = R r k j) :
    HugeURegs r l slot sp lim i anchor :=
  ⟨(eq 7 (by decide) (by decide)).trans u.di,
    (eq 2 (by decide) (by decide)).trans u.dx,
    (eq 6 (by decide) (by decide)).trans u.si,
    (eq 0 (by decide) (by decide)).trans u.ax,
    (eq 1 (by decide) (by decide)).trans u.cx,
    (eq 4 (by decide) (by decide)).trans u.ptr,
    (eq 8 (by decide) (by decide)).trans u.r8,
    (eq 3 (by decide) (by decide)).trans u.bx,
    fun j hj => (eq j (by intro he; subst j; exact absurd hj (by decide))
      (by intro he; subst j; exact absurd hj (by decide))).trans (u.upper j hj)⟩

theorem hugeUnmapProbe (o : Ordinary r) (h : Here r k root 0x207b4b)
    (u : HugeURegs r k slot sp lim i anchor) (lt : i < 16384)
    (rd : Backed (M r k) (hugePde slot i) 8) :
    Walk r k (k+4) root 0x207b5b noWrite ∧ HugeURegs r (k+4) slot sp lim i anchor ∧
    R r (k+4) 9 = hugeVaAt i + 0xfffffffe00000000 ∧
    cc (stage r (k+4)) 4 = decide (hugeAbsent (M r k) slot i) := by
  have a : Put r k root 0x207b4f 9 (R r k 0 + (R r k 8 <<< 0) + 0) := put h.bank
    (Channel.lea64Step o h.dest 0x4e (by decide) 1 (.sib 0 (some 8) 0 .none)
      (by decide) rfl rfl bytes207b4b)
  have b : Put r (k+1) root 0x207b52 10 (R r (k+1) 9) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x4d 0xca (by decide) rfl bytes207b4f)
  have c : Put r (k+2) root 0x207b56 10 (R r (k+2) 10 >>> 18) := put b.atEnd.bank
    (Trap.shr64Imm8Step o b.atEnd.dest 0x49 0xea 18 (by decide) rfl rfl bytes207b52).1
  have off : R r (k+1) 9 = hugeVaAt i + 0xfffffffe00000000 := by
    rw [a.val,u.ax,u.r8]
    simp
  have addr : R r (k+3) 2 + (R r (k+3) 10 <<< 0) + 0 = hugePde slot i := by
    rw [c.other 2 (by decide),b.other 2 (by decide),a.other 2 (by decide),u.dx,c.val,b.val,off,
      (hugeVaOffset (Nat.le_of_lt lt)).2.1]
    simp [hugePde]
  have tr := (a.trail.trans b.trail).trans c.trail
  obtain ⟨rd',same⟩ := moveHugePde tr lt rd (fun _ _ z => z)
  have oneByte : Backed (M r (k+3)) (hugePde slot i) 1 :=
    ⟨rd'.lo,by have := rd'.hi; omega,fun j hj => rd'.live j (by omega)⟩
  obtain ⟨check,flag⟩ := Channel.testMem8Imm8RexStep o c.atEnd.dest 0x42 (by decide)
    (.sib 2 (some 10) 0 .none) (by decide) rfl rfl 1 bytes207b56 addr oneByte
  have d : Keep r (k+3) root 0x207b5b := keep c.atEnd.bank check
  refine ⟨⟨d.atEnd,tr.trans d.trail⟩,u.move ?_,?_,?_⟩
  · intro j j9 j10
    rw [d.regs,c.other j j10,b.other j j10,a.other j j9]
  · rw [d.regs,c.other 9 (by decide),b.other 9 (by decide),off]
  · change cc (stage r (k+4)) 4 = decide (hugeAbsent (M r (k+3)) slot i) at flag
    rw [flag,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact same

structure HugeRemoval (r : KernelRun) (k l : Nat) (s : Fin 16) (i : Nat) : Prop where
  trail : Trail r k l (pairMask s (hugePde s i))
  pages : mappedCount r l s =
    if hugeAbsent (M r k) s i then mappedCount r k s else mappedCount r k s - 512
  entry : D r l (hugePde s i) 64 =
    if hugeAbsent (M r k) s i then D r k (hugePde s i) 64 else 0
  skip : hugeAbsent (M r k) s i → Trail r k l noWrite
  rd : Backed (M r l) (hugePde s i) 8

theorem hugeUnmapOne (o : Ordinary r) (h : Here r k root 0x207b4b)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (u : HugeURegs r k slot sp lim i anchor) (lt : i < 16384)
    (rd : Backed (M r k) (hugePde slot i) 8) :
    ∃ l, Here r l root 0x207b40 ∧ HugeURegs r l slot sp lim i anchor ∧
      kernelPaths slot (M r l) ∧ HugeRemoval r k l slot i := by
  obtain ⟨a,regs,r9,hz⟩ := hugeUnmapProbe o h u lt rd
  by_cases miss : hugeAbsent (M r k) slot i
  · have b : Keep r (k+4) root 0x207b40 := keep a.atEnd.bank
      (cond8 o a.atEnd.dest 4 0xe3 true (hz.trans (decide_eq_true miss)) bytes207b5b (by decide))
    have tr := a.trail.trans b.trail
    refine ⟨_,b.atEnd,regs.move (fun j _ _ => b.regs j),kernelPathsOfTrail paths tr (fun _ e => False.elim e),
      tr.widen (fun _ e => False.elim e),?_,?_,(fun _ => tr),(moveHugePde tr lt rd (fun _ _ e => e)).1⟩
    · rw [ite_eq_left miss,countRead tr]
    · rw [ite_eq_left miss,sameHugeWord tr lt slot (fun _ _ e => e)]
  have b : Keep r (k+4) root 0x207b5d := keep a.atEnd.bank
    (cond8 o a.atEnd.dest 4 0xe3 false (hz.trans (decide_eq_false miss)) bytes207b5b (by decide))
  have c : Put r (k+5) root 0x207b61 9 (R r (k+5) 9 >>> 21) := put b.atEnd.bank
    (Trap.shr64Imm8Step o b.atEnd.dest 0x49 0xe9 21 (by decide) rfl rfl bytes207b5d).1
  have pre := (a.trail.trans b.trail).trans c.trail
  have tab := kernelPathsOfTrail paths pre (fun _ e => False.elim e)
  have rd' := (moveHugePde pre lt rd (fun _ _ e => e)).1
  have va := hugeVaOffset (Nat.le_of_lt lt)
  have addr : R r (k+6) 2 + (R r (k+6) 9 <<< 3) + 0 = hugePde slot i := by
    rw [c.other 2 (by decide),b.regs,regs.dx,c.val,b.regs,r9,va.2.2]
    exact hugePdeIndex slot _
  have d := hugeUnmapCommit o c.atEnd base tab lt rfl addr rd'
    (by rw [c.other 7 (by decide),b.regs,regs.di])
  have e : Keep r (k+8) root 0x207b40 := keep d.atEnd.bank
    (jump8 o d.atEnd.dest 0xca bytes207b74 (by decide))
  refine ⟨_,e.atEnd,regs.move ?_,kernelPathsOfTrail d.paths e.trail (fun _ z => False.elim z),
    (pre.before d.trail).after e.trail,?_,?_,(fun z => False.elim (miss z)),(moveHugePde e.trail lt d.rd (fun _ _ z => z)).1⟩
  · intro j j9 _
    rw [e.regs,d.regs,c.other j j9,b.regs]
  · rw [ite_eq_right miss,countRead e.trail]
    exact d.pages.trans (congrArg (· - 512) (countRead pre slot))
  · rw [ite_eq_right miss,sameHugeWord e.trail lt slot (fun _ _ z => z)]; exact d.entry

theorem hugeUnmapAdvance (o : Ordinary r) (h : Here r k root 0x207b40)
    (u : HugeURegs r k slot sp lim i anchor) :
    Walk r k (k+3) root (if (hugeVaAt (i+1)).toNat < lim.toNat then 0x207b4b else 0x207b76) noWrite ∧
    HugeURegs r (k+3) slot sp lim (i+1) anchor := by
  have a := op207b40 o h
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o a.atEnd.dest 0x48 0xf0 (by decide) rfl bytes207b46
  have b : Keep r (k+1) root 0x207b49 := keep a.atEnd.bank cmp
  change flags _ = cmpSpec (R r (k+1) 0) (R r (k+1) 6) at hf
  rw [a.val,u.ax,hugeVaSucc,a.other 6 (by decide),u.si] at hf
  have c : Keep r (k+2) root (if (hugeVaAt (i+1)).toNat < lim.toNat then 0x207b4b else 0x207b76) := by
    have s := keep b.atEnd.bank (cond8 o b.atEnd.dest 3 0x2b _ (geFlag hf) bytes207b49 (by decide))
    by_cases lt : (hugeVaAt (i+1)).toNat < lim.toNat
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
    (eq 8 (by decide)).trans u.r8,(eq 3 (by decide)).trans u.bx,
    fun j hj => (eq j (by intro he; subst j; exact absurd hj (by decide))).trans (u.upper j hj)⟩
  rw [c.regs,b.regs,a.val,u.ax,hugeVaSucc]

end VmClock
end JobChannel.HTTPS.Agent.Low
