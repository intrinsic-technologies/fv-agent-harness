import Harness.Proofs.ExecCore
import Harness.Proofs.ForkFields
import Harness.Proofs.TrapOps
import Harness.Proofs.RamfsResolveOps
import Harness.Proofs.CopyFault
import Harness.Proofs.ExecVecHybrid
import Harness.Proofs.IoLoad
import Harness.Proofs.HugeOps

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low.Channel.ExecVec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop ForkBytes
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (M)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)
variable {r : KernelRun} {k l j n : Nat} {root ret p q sp a v base : Word}
variable {s : Fin 16} {env : Bool} {P : Word → Prop}

def saved (sp : Word) := sp - 8 + (0xd0#8).signExtend 64
def target (sp : Word) := sp - 8 + (0xb0#8).signExtend 64
def used (r : KernelRun) (k : Nat) := memLoad (M r k) 0x210b18 64

def Foot (sp x : Word) := StackPart (saved sp) x ∨ (0x210b10 ≤ x.toNat ∧ x.toNat < 0x211c20)

def StableReg (i : BitVec 5) := i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 14
instance (i : BitVec 5) : Decidable (StableReg i) := by unfold StableReg; infer_instance

structure Steps (r : KernelRun) (k l : Nat) (sp : Word) : Prop where
  flow : Flow r k l (Foot sp)
  regs : ∀ i, StableReg i → reg (stage r l) i = reg (stage r k) i
  fit : (used r k).toNat ≤ 4096 → (used r l).toNat ≤ 4096

theorem Steps.trans (h : Steps r k l sp) (t : Steps r l j sp) : Steps r k j sp :=
  ⟨h.flow.trans t.flow,fun i hi => (t.regs i hi).trans (h.regs i hi),t.fit ∘ h.fit⟩

theorem usedStill (h : Still r k l) : used r l = used r k :=
  stillMemLoadEq h 0x210b18 64 (by decide)

theorem Steps.still (h : Still r k l)
    (regEq : ∀ i, StableReg i → reg (stage r l) i = reg (stage r k) i) :
    Steps r k l sp :=
  ⟨.plain h,regEq,by rw [usedStill h]; exact id⟩

theorem keep {q : Word} (h : Retained r k root q) : Steps r k (k+1) sp :=
  .still h.still fun i _ => h.regs i

theorem put {q : Word} {d : BitVec 5} (h : Changed r k root q d v)
    (free : ¬ StableReg d) : Steps r k (k+1) sp :=
  .still h.still fun i hi => h.other i fun e => free (e ▸ hi)

theorem sameUsed (fl : Flow r k l P)
    (away : ∀ x, P x → x.toNat < 0x210b18 ∨ 0x210b20 ≤ x.toNat) :
    used r l = used r k := by
  apply flowMemLoadEq fl 0x210b18 64 (by decide)
  intro i hi bad
  have eq : ((0x210b18 : Word) + BitVec.ofNat 64 i).toNat = 0x210b18 + i :=
    small_add (a := 0x210b18) (i := i) (by change 0x210b18+i < _; omega)
  have := away _ bad
  omega

structure Locals (m : Ram) (sp : Word) : Prop where
  start : Cell m (execSP sp - 8)
  word : Cell m (target sp)
  slot : Cell m (saved sp)

theorem Locals.layout {m : Ram} (h : Locals m sp) :
    (execSP sp).toNat ≤ (target sp).toNat ∧ (target sp).toNat+8 ≤ (saved sp).toNat ∧
    (saved sp).toNat+8 = (execBase sp).toNat := by
  have low := h.start.lo
  have high := h.start.hi
  have et : target sp = (execSP sp-8) + 40 := by
    unfold target execSP execBase
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have es : saved sp = (execSP sp-8) + 72 := by
    unfold saved execSP execBase
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have eb : execBase sp = (execSP sp-8) + 80 := by
    unfold execSP
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have ep := stepUp h.start
  rw [BitVec.sub_add_cancel] at ep
  rw [et,es,eb,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_add,
    show (40 : Word).toNat = 40 from rfl,show (72 : Word).toNat = 72 from rfl,
    show (80 : Word).toNat = 80 from rfl]
  omega

theorem Locals.move (h : Locals (M r k) sp) (fl : Flow r k l P) : Locals (M r l) sp :=
  ⟨fl.cell h.start,fl.cell h.word,fl.cell h.slot⟩

theorem Locals.savedEq (h : Locals (M r k) sp) (fl : Flow r k l (Foot sp)) :
    memLoad (M r l) (saved sp) 64 = memLoad (M r k) (saved sp) 64 := by
  apply flowMemLoadEq fl (saved sp) 64 h.slot.hi
  intro i hi
  have lo := h.slot.lo
  have lim := h.slot.hi
  have := small_add (a := saved sp) (i := i) (by omega)
  unfold Foot StackPart
  omega

theorem Locals.scratch (h : Locals (M r k) sp) (fl : Flow r k l (Foot sp)) :
    Flow r k l (ExecScratch (execBase sp)) := by
  have lim := h.layout.2.2
  apply fl.allow
  unfold Foot ExecScratch StackPart
  intros
  omega

theorem Locals.bounds (h : Locals (M r k) sp) :
    ∀ x, Foot sp x → 0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000 := by
  have := h.slot.hi
  unfold Foot StackPart
  intros
  omega

def PointerRead (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (addr : Word) :=
  (∃ live, Transfer.CopyContext r k root s live addr 8) ∨
  (∃ pa, Transfer.HybridCopy.Context r k root s addr 8 false pa) ∨
  Transfer.InvalidUserSpan (M r k) s addr 8 false

structure Access (r : KernelRun) (k : Nat) (root sp : Word) (s : Fin 16) (base : Word) : Prop where
  words : Locals (M r k) sp
  data : LiveTables (M r k)
  map : Direct.Mapped r k root
  vector : ∀ i < 32, PointerRead r k root s (base + num (i*8))
  chars : ∀ v n, n ≤ 4096 → RamfsPath.CharPages (M r k) s v n

theorem Access.transport (a : Access r k root sp s base) (fl : Flow r k l P)
    (bounds : ∀ x, P x → 0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000) :
    Access r l root sp s base := by
  have low : ∀ x : Word, x.toNat < 0x20d210 → (M r l)[x]? = (M r k)[x]? :=
    fun x hx => fl.frame x (.inl (by omega)) (fun e => by have := bounds x e; omega)
  have high : Held r k l := by
    refine ⟨?_,fl.fixed⟩
    intro x hx
    apply fl.frame x (.inr hx)
    intro e
    have := bounds x e
    unfold remoteByte at hx
    omega
  refine ⟨a.words.move fl,a.data.flow fl,a.map.keep high,?_,fun v n hn =>
    (a.chars v n hn).moveLayout low high.ram⟩
  intro i hi
  rcases a.vector i hi with ⟨live,ctx⟩|⟨pa,ctx⟩|bad
  · exact .inl ⟨live,StackCopy.preserveContext ctx fl bounds⟩
  · have size := ctx.words.sizeWord.keep low
    refine .inr (.inl ⟨pa,ctx.map.keep high,⟨ctx.words.toRow.preserveLow low,size.size,size.read⟩,
      ctx.span.keep high.ram,?_⟩)
    intro j hj
    rw [high.ram _ (.inr (ctx.span.bounds hj).1)]
    exact ctx.resident j hj
  · exact .inr (.inr (bad.preserve (by decide) low high.ram))

theorem Access.move (a : Access r k root sp s base) (fl : Flow r k l (Foot sp)) :
    Access r l root sp s base :=
  a.transport fl a.words.bounds

structure Ready (r : KernelRun) (k : Nat) (root sp : Word) (s : Fin 16) (base : Word)
    (env : Bool) : Prop extends Access r k root sp s base where
  room : Space (M r k) (execSP sp) 12
  ptr : reg (stage r k) 4 = execSP sp
  bp : reg (stage r k) 5 = sp - 8
  bx : reg (stage r k) 3 = Roles.procAddr s
  source : if env then reg (stage r k) 12 = target sp ∧ memLoad (M r k) (saved sp) 64 = base
    else reg (stage r k) 12 = base
  fit : (used r k).toNat ≤ 4096

theorem Ready.move (a : Ready r k root sp s base env) (fl : Steps r k l sp) :
    Ready r l root sp s base env := by
  refine ⟨a.toAccess.move fl.flow,flowSpace fl.flow a.room,(fl.regs 4 (by decide)).trans a.ptr,
    (fl.regs 5 (by decide)).trans a.bp,(fl.regs 3 (by decide)).trans a.bx,?_,fl.fit a.fit⟩
  rw [fl.regs 12 (by decide),a.words.savedEq fl.flow]
  exact a.source

def pc (env : Bool) (a : Word) := if env then a + 0x110 else a

end JobChannel.HTTPS.Agent.Low.Channel.ExecVec
