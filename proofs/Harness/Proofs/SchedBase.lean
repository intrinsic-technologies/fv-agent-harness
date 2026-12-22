import Harness.Proofs.SpecSupport.Platform.StackFloor
import Harness.Proofs.PipePrologue
import Harness.Proofs.PipeEpilogue
import Harness.Proofs.SchedVendor
import Harness.Spec.Agent.PipesTape

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched

abbrev R (r : KernelRun) (k : Nat) := reg (stage r k)
abbrev D (r : KernelRun) (k : Nat) := memLoad (M r k)
abbrev Z (r : KernelRun) (k : Nat) := cc (stage r k) 4
abbrev Slot := Fin 16
abbrev proc (i : Slot) := Roles.procAddr i
def disp (i : Slot) : Word := BitVec.ofNat 64 (912*i.val)
def field (i : Slot) (off : Nat) : Word := BitVec.ofNat 64 (0x20d210 + 912*i.val + off)
def idx (i : Slot) : Word := BitVec.ofNat 64 i.val
def row (s : Slot) (j : Nat) : Word := field s (512 + 8*j)
def plus (w : Word) (off : Nat) := w + BitVec.ofNat 64 off
def down (w : Word) (off : Nat) := w - BitVec.ofNat 64 off
def rootOf (c : Option Slot) := c.elim c6iMetalLayout.kernelPml4 c6iMetalLayout.slotPml4
def key (c : Option Slot) : BitVec 32 := c.elim 0xffffffff (fun s => BitVec.ofNat 32 s.val)
def IsRoot (a : Word) := a = c6iMetalLayout.kernelPml4 ∨ ∃ i, a = c6iMetalLayout.slotPml4 i

theorem rootOk (c : Option Slot) : IsRoot (rootOf c) := by
  cases c with
  | none => exact .inl rfl
  | some s => exact .inr ⟨s,rfl⟩

theorem rootBits (h : IsRoot a) : a.toNat % 4096 = 0 ∧ a.toNat < 2^32 ∧
    BitVec.and a (BitVec.not 0xfe7#64) = a := by
  rcases h with rfl|⟨s,rfl⟩
  · decide +kernel
  · exact (by decide +kernel : ∀ j, (c6iMetalLayout.slotPml4 j).toNat % 4096 = 0 ∧
      (c6iMetalLayout.slotPml4 j).toNat < 2^32 ∧ BitVec.and (c6iMetalLayout.slotPml4 j)
        (BitVec.not 0xfe7#64) = c6iMetalLayout.slotPml4 j) s

theorem fieldNat (s : Slot) {j : Nat} (hj : j ≤ 912) :
    (field s j).toNat = 0x20d210 + 912*s.val + j := by
  rw [field,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem rowNat (s : Slot) {j : Nat} (hj : j < 22) :
    (row s j).toNat = 0x20d210 + 912*s.val + (512 + 8*j) := fieldNat s (by omega)

theorem procNat (s : Slot) : (proc s).toNat = 0x20d210 + 912*s.val := by
  simp only [proc,Roles.procAddr,Nat.mul_comm s.val,BitVec.toNat_ofNat]
  omega

theorem layoutPinned (s : Slot) :
    (proc s).toNat % 16 = 0 ∧ proc s = field s 0 ∧
    proc s + 512 = row s 0 ∧ proc s + 0x270 = row s 14 ∧
    proc s + 0x2b0 = field s 688 ∧ proc s + 0x2cc = field s 716 ∧
    proc s + 0x2d8 = field s 728 ∧ proc s + 0x2e0 = field s 736 ∧
    (proc s).toNat + 0x390 ≤ 0x211d60 := by
  revert s
  decide +kernel

def area (b : Word) (size y : Nat) := b.toNat ≤ y ∧ y < b.toNat + size
def localStack (sp : Word) (y : Nat) := 0x1200000 ≤ y ∧ y < sp.toNat
def noWrite : Nat → Prop := fun _ => False
def region (x : Word) := x.toNat < 0x1600000 ∨ remoteByte x
def schedulerByte (y : Nat) :=
  (0x20d000 ≤ y ∧ y < 0x210b10) ∨ (stackFloor ≤ y ∧ y < 0x1600000)

structure Bank (r : KernelRun) (k : Nat) : Prop where
  live : ∀ x : Word, schedulerByte x.toNat → ((M r k)[x]?).isSome
  tables : ∀ b, IsRoot b → LowTables (TableBytes c6iMetalLayout) b ceiling (M r k)

structure Here (r : KernelRun) (k : Nat) (root p : Word) : Prop where
  dest : Reached r k root p
  bank : Bank r k

def KeptControls (s t : Cpu) : Prop :=
  SameControls s t ∧ t.IA32_EFER = s.IA32_EFER

theorem KeptControls.refl (s : Cpu) : KeptControls s s :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem KeptControls.trans {a b c : Cpu} (h : KeptControls a b) (g : KeptControls b c) :
    KeptControls a c :=
  ⟨⟨g.1.xcr0.trans h.1.xcr0, g.1.cr0.trans h.1.cr0, g.1.cr4.trans h.1.cr4,
    g.1.pat.trans h.1.pat, g.1.mtrrDefType.trans h.1.mtrrDefType,
    g.1.mtrrFixed.trans h.1.mtrrFixed, g.1.mtrrBase.trans h.1.mtrrBase,
    g.1.mtrrMask.trans h.1.mtrrMask, g.1.smrrBase.trans h.1.smrrBase,
    g.1.smrrMask.trans h.1.smrrMask, g.1.smm.trans h.1.smm⟩,
   g.2.trans h.2⟩

theorem KeptControls.ofFixed (f : fixedPart t = fixedPart s) : KeptControls s t :=
  ⟨SameControls.of_fixedPart f, congrArg (·.IA32_EFER) f⟩

structure Trail (r : KernelRun) (k l : Nat) (writes : Nat → Prop) : Prop where
  order : k ≤ l
  quiet : ∀ j, k ≤ j → j < l → NoIssue r j
  tick : ∀ j, k ≤ j → j < l → ∀ x : Word, x.toNat < 0x1200000 → ¬writes x.toNat →
    (M r (j+1))[x]? = (M r j)[x]?
  frame : ∀ x : Word, region x → ¬writes x.toNat →
    (M r l)[x]? = (M r k)[x]?
  ctrl : KeptControls (stage r k) (stage r l)

variable {A B C : Nat → Prop}
theorem Trail.refl : Trail r k k A :=
  ⟨by omega,by intros; omega,by intros; omega,fun _ _ _ => rfl,.refl _⟩

theorem Trail.widen (h : Trail r k l A) (f : ∀ y, A y → B y) : Trail r k l B :=
  ⟨h.order,h.quiet,fun j lo hi x xlo miss => h.tick j lo hi x xlo (mt (f _) miss),
    fun x ok miss => h.frame x ok (mt (f _) miss),h.ctrl⟩

theorem Trail.trans (h : Trail r k l A) (g : Trail r l u A) : Trail r k u A := by
  refine ⟨Nat.le_trans h.order g.order,?_,?_,fun x ok miss => (g.frame x ok miss).trans (h.frame x ok miss),
    h.ctrl.trans g.ctrl⟩
  · intro j lo hi
    by_cases lt : j < l
    · exact h.quiet j lo lt
    exact g.quiet j (by omega) hi
  · intro j lo hi
    by_cases lt : j < l
    · exact h.tick j lo lt
    exact g.tick j (by omega) hi

theorem Trail.join (h : Trail r k l A) (g : Trail r l u B) :
    Trail r k u (fun y => A y ∨ B y) :=
  (h.widen fun _ => Or.inl).trans (g.widen fun _ => Or.inr)

theorem Trail.before (h : Trail r k l noWrite) (g : Trail r l u A) : Trail r k u A :=
  (h.widen fun _ e => False.elim e).trans g

theorem Trail.after (h : Trail r k l A) (g : Trail r l u noWrite) : Trail r k u A :=
  h.trans (g.widen fun _ e => False.elim e)

theorem Trail.byte (h : Trail r k l A) (x : Word) (ok : region x) (miss : ¬ A x.toNat) :
    (M r l)[x]? = (M r k)[x]? :=
  h.frame x ok miss

theorem loadEq {m m' : Ram} (a : Word) (n : Nat)
    (eq : ∀ i < n/8, m[a + BitVec.ofNat 64 i]? = m'[a + BitVec.ofNat 64 i]?) :
    memLoad m a n = memLoad m' a n := by
  have each : ∀ i ∈ List.range (n/8), memByte m (a + BitVec.ofNat 64 i) =
      memByte m' (a + BitVec.ofNat 64 i) :=
    fun i hi => congrArg (fun w : Option UInt8 => w.getD 0) (eq _ (List.mem_range.mp hi))
  unfold memLoad
  generalize (0 : BitVec n) = init
  revert each
  induction List.range (n/8) generalizing init with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,List.foldl_cons,all i List.mem_cons_self]
    exact ih _ fun j mem => all _ (List.mem_cons_of_mem _ mem)

theorem Trail.read (h : Trail r k l A) (a : Word) (n : Nat)
    (hi : a.toNat + n/8 ≤ 0x1600000) (miss : ∀ y, area a (n/8) y → ¬ A y) :
    D r l a n = D r k a n := by
  apply loadEq
  intro i lt
  have pos := small_add (a := a) (i := i) (by omega)
  exact h.byte _ (.inl (by omega)) (miss _ (by unfold area; omega))

theorem Trail.below (h : Trail r k l noWrite) : Below (M r l) (M r k) :=
  fun y hy => h.byte y (.inl hy) id

theorem Trail.high (h : Trail r k l A) (bound : ∀ y, A y → y < 0x1600000) :
    High (M r l) (M r k) := by
  intro y hy
  apply h.byte y (.inr hy)
  intro hit
  have := bound _ hit
  unfold remoteByte at hy
  omega

theorem Bank.move (h : Bank r k)
    (live : ∀ x : Word, x.toNat < 0x1600000 → ((M r k)[x]?).isSome → ((M r l)[x]?).isSome)
    (high : High (M r l) (M r k)) : Bank r l := by
  refine ⟨fun x ok => live x (by unfold schedulerByte at ok; omega) (h.live x ok),?_⟩
  intro b hb
  apply (h.tables b hb).of_agree
  exact fun x hx => high x (.inl hx)

def loc (a : Word) (bytes : Nat) :=
  (0x20d000 ≤ a.toNat ∧ a.toNat + bytes ≤ 0x210b10) ∨
  (stackFloor ≤ a.toNat ∧ a.toNat + bytes ≤ 0x1600000)

theorem Bank.wr (h : Bank r k) (ok : loc a n) :
    Writable (stage r k).external.ram a n := by
  rw [stage_ram]
  unfold loc at ok
  have := stackFloor_min
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro j lt
    apply h.live
    rw [small_add (by omega)]
    unfold schedulerByte
    omega
  · intro j lt hit
    have low : 0x1a00000 ≤ (a + BitVec.ofNat 64 j).toNat := hit.1
    rw [small_add (by omega)] at low
    omega

theorem Bank.cell (h : Bank r k) (lo : stackFloor ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1600000) :
    Cell (M r k) a := by
  refine ⟨Nat.le_trans stackFloor_min lo,hi,fun j lt => h.live _ (.inr ?_)⟩
  rw [small_add (by omega)]
  omega

structure Walk (r : KernelRun) (k l : Nat) (root q : Word) (A : Nat → Prop) : Prop where
  atEnd : Here r l root q
  trail : Trail r k l A

structure Put (r : KernelRun) (k : Nat) (root q : Word) (d : BitVec 5) (w : Word) : Prop
    extends Walk r k (k+1) root q noWrite where
  val : R r (k+1) d = w
  fixed : fixedPart (stage r (k+1)) = fixedPart (stage r k)
  other : ∀ j, j ≠ d → R r (k+1) j = R r k j

structure PrivKeep (r : KernelRun) (k : Nat) (root q : Word) : Prop
    extends Walk r k (k+1) root q noWrite where
  regs : ∀ j, R r (k+1) j = R r k j

structure Keep (r : KernelRun) (k : Nat) (root q : Word) : Prop
    extends PrivKeep r k root q where
  fixed : fixedPart (stage r (k+1)) = fixedPart (stage r k)

theorem Bank.same (b : Bank r k) (low : Below (M r l) (M r k))
    (hi : High (M r l) (M r k)) : Bank r l :=
  b.move (fun x hx v => by rw [low _ hx]; exact v) hi

theorem one (quiet : NoIssue r k) (eq : ∀ x : Word, region x → ¬ A x.toNat →
    (M r (k+1))[x]? = (M r k)[x]?) (ctrl : KeptControls (stage r k) (stage r (k+1))) :
    Trail r k (k+1) A := by
  refine ⟨by omega,?_,?_,eq,ctrl⟩
  · intro j lo hi
    have hj : j = k := by omega
    subst j
    exact quiet
  · intro j lo hi x xlo miss
    have hj : j = k := by omega
    subst j
    exact eq x (.inl (by omega)) miss

theorem sameWalk (b : Bank r k) (step : Next r k root q) :
    Walk r k (k+1) root q noWrite := by
  refine ⟨⟨step.dest,b.same step.below step.high.ram⟩,one step.quiet ?_ (.ofFixed step.high.fixed)⟩
  rintro x (lo|hi) _
  · exact step.below x lo
  · exact step.high.ram x hi

theorem put (b : Bank r k) (step : Changed r k root q d w) : Put r k root q d w :=
  ⟨sameWalk b step.toNext,step.val,step.high.fixed,step.other⟩

theorem keep (b : Bank r k) (step : Retained r k root q) : Keep r k root q :=
  ⟨⟨sameWalk b step.toNext,step.regs⟩,step.high.fixed⟩

structure Write (r : KernelRun) (k : Nat) (root q a : Word) {n : Nat} (v : BitVec n) : Prop
    extends Walk r k (k+1) root q (area a (n/8)) where
  fixed : fixedPart (stage r (k+1)) = fixedPart (stage r k)
  val : D r (k+1) a n = v
  regs : ∀ j, R r (k+1) j = R r k j

theorem writeWalk (b : Bank r k) (dest : Reached r (k+1) root q)
    (quiet : NoIssue r k) (after : After r k a v) (high : High (M r (k+1)) (M r k))
    (hi : a.toNat + n/8 ≤ 0x1600000) (ctrl : KeptControls (stage r k) (stage r (k+1))) :
    Walk r k (k+1) root q (area a (n/8)) := by
  refine ⟨⟨dest,b.move ?_ high⟩,one quiet ?_ ctrl⟩
  · intro x hx live
    rw [after _ hx]
    exact memStore_isSome _ _ _ _ live
  · rintro x (lo|hx) miss
    · rw [after _ lo]
      apply memStore_getElem?_of_ne
      intro j lt eq
      have pos := small_add (a := a) (i := j) (by omega)
      rw [eq] at pos
      exact miss (by unfold area; omega)
    · exact high x hx

theorem write (o : Ordinary r) (b : Bank r k) (covered : r.Covered k)
    (step : @Store (binding r k) root (stage r k) t q a n v)
    (hi : a.toNat + n/8 ≤ 0x1600000) (div : n % 8 = 0) (size : n ≤ 128) :
    Write r k root q a v := by
  letI := binding r k
  have eff : EffectAt r k root t q a v := step.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  refine ⟨writeWalk b (res.atNext o step.ready step.pc covered) (eff.noIssue o.booted hi)
    (afterStore o.booted covered eff) (eff.high o.booted covered hi) hi (.ofFixed (eff.held o covered hi).fixed),(eff.held o covered hi).fixed,?_,?_⟩
  · refine Eq.trans (loadEq _ _ ?_) (memLoad_memStore (M r k) a div size v)
    intro j lt
    exact eff.after o.booted covered (by rw [small_add (by omega)]; omega)
  · intro j
    unfold R
    rw [res.next o]
    exact step.regs j

end Sched
end JobChannel.HTTPS.Agent.Low
