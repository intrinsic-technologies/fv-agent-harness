import Harness.Proofs.RamfsPathBytes
import Harness.Proofs.HybridBytes
import Harness.Proofs.CopyByte
import Harness.Proofs.PipeReturnValues
import Harness.Proofs.PipeDescriptorSteps
import X86Proofs.Instructions.Mov.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.AccImm32.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.RM.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Cmp.Generated.R8M8.Triple
import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RRImm32.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Generated.RM.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Mul.Generated.R.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.Imm32.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Sar.Generated.R.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Shl.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RM.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.AccImm8.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Refine.Field

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

variable {pa : Word}

open X86Proofs.CFG X86Proofs.Lift in
private theorem fetchChar [Bindings] {s : Cpu}
    {C : Prop} (h : At root s 0x205e1c C) (map : Direct.Enabled root s)
    (ok : Direct.Upper s.external.ram pa) (addr : reg s 2 = pa + Direct.directOffset) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s 3 fun t =>
      writeResult (dataAccess t "load") (.reg 1 : Operand 32)
        ((memLoad s.external pa 8).setWidth 32) (BitVec.add s.RIP 3#64))) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have seen := (b205e1c.fetch (s := s) h.code).bytesAt
  rw [←h.pc] at seen
  refine Direct.movzx32_step h.ready map [] (by simp)
    (by decide) rfl rfl rfl rfl 1 (.base 2 .none) (by decide)
    ⟨(fun h => by contradiction),rfl,rfl,rfl,rfl,rfl⟩ ⟨h.ready.dsCode,h.ready.dsData⟩
    seen (by rw [h.pc]; decide) ?_
  apply ok.span
  change reg s 2 + 0 = _
  rw [show ∀ x : Word, x + 0 = x by simp,addr]

open X86Proofs.CFG X86Proofs.Lift in
theorem loadChar (o : Ordinary r) (h : Reached r k root 0x205e1c)
    (map : Direct.Mapped r k root) (ok : Direct.Upper (r.state k).cpu.external pa)
    (addr : reg (stage r k) 2 = pa + Direct.directOffset) :
    Changed r k root 0x205e1f 1 ((memLoad (r.state k).cpu.external pa 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  rw [←stage_ram] at ok
  let s := stage r k
  let v := fun _ : Cpu => (memLoad s.external pa 8).setWidth 32
  let next := BitVec.add s.RIP 3#64
  let t := X86Proofs.afterStep s 3 fun t =>
    writeResult (dataAccess t "load") (.reg 1 : Operand 32) (v t) next
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_load s 3 1 v next
  have edge : Fetched r k root t 0x205e1f :=
    ⟨fetchChar h map ok addr,h.ready.change fix rfl,
      (afterStep_load_rip h.ready.toReady 3 (.reg 1) v next).trans
        (by unfold next s; rw [h.pc]; rfl),rfl,fix,h.covered⟩
  refine Fetched.change edge o ?_ (fun j ne =>
    (AgreesExcept.afterStep_load s 3 1 v next).agree (.reg j) (by simp; exact ne) rfl)
  change (Operand.reg 1 : Operand 64).read t = _
  unfold t
  rw [Operand.read_afterStep]
  simp only [Operand.read_writeResult_self32,v,s,ok.load,stage_ram]
  exact BitVec.setWidth_setWidth (by decide)

namespace Code

abbrev Gpr := BitVec 5

structure View where
  pc : Word
  g : Gpr → Word
  ram : Ram
  test : BitVec 4 := 0
  bit : Bool := false

variable {s : View} {x y : Word} {j : Gpr} {bits : Nat} {ccid : BitVec 4} {b : Bool}

def put (g : Gpr → Word) (dst : Gpr) (v : Word) : Gpr → Word :=
  fun i => if i = dst then v else g i

def View.go (s : View) (p : Word) : View := ⟨p,s.g,s.ram,0,false⟩
def View.set (s : View) (p : Word) (j : Gpr) (v : Word) : View :=
  ⟨p,put s.g j v,s.ram,0,false⟩
def View.signal (s : View) (i : BitVec 4) (b : Bool) : View := {s with test := i, bit := b}
def View.write (s : View) (p a : Word) {n : Nat} (v : BitVec n) : View :=
  ⟨p,s.g,memStore s.ram a v,0,false⟩
def View.push (s : View) (p v : Word) : View :=
  {s.write p (s.g 4 - 8) v with g := put s.g 4 (s.g 4 - 8)}
def View.pop (s : View) (p : Word) (d : Gpr) : View :=
  ⟨p,put (put s.g d (memLoad s.ram (s.g 4) 64)) 4 (s.g 4 + 8),s.ram,0,false⟩

structure Mirrors (r : KernelRun) (k : Nat) (s : View) : Prop where
  regs : ∀ j, reg (stage r k) j = s.g j
  mem : ∀ x, Protected x → (r.state k).cpu.external[x]? = s.ram[x]?
  flag : s.test ≠ 0 → cc (stage r k) s.test = s.bit

def initial (r : KernelRun) (k : Nat) (p : Word) : View :=
  ⟨p,reg (stage r k),(r.state k).cpu.external,0,false⟩

theorem beginView : Mirrors r k (initial r k p) :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun h => False.elim (h rfl)⟩

structure Readable (s : View) (a : Word) (n : Nat) : Prop where
  backed : Backed s.ram a n
  covered : ∀ i < n, Protected (a + BitVec.ofNat 64 i)

structure WritableBytes (s : View) (a : Word) (n : Nat) (P : Word → Prop) : Prop where
  backed : Backed s.ram a n
  hi : a.toNat + n ≤ 0x1600000
  mask : ∀ i < n, P (a + BitVec.ofNat 64 i)

structure StackSlot (s : View) (P : Word → Prop) : Prop where
  cell : Cell s.ram (s.g 4 - 8)
  mask : ∀ i < 8, P (s.g 4 - 8 + BitVec.ofNat 64 i)

private theorem load_eq (m1 m2 : Ram) (a : Word) (n : Nat)
    (eq : ∀ i < n / 8, m1[a + BitVec.ofNat 64 i]? = m2[a + BitVec.ofNat 64 i]?) :
    memLoad m1 a n = memLoad m2 a n :=
  memLoad_congr fun i hi => congrArg (fun o : Option UInt8 => o.getD 0) (eq i hi)

theorem Mirrors.backed (u : Mirrors r k s) (g : Readable s a bits) :
    Backed (r.state k).cpu.external a bits :=
  ⟨g.backed.lo,g.backed.hi,fun j hj => by rw [u.mem _ (g.covered j hj)]; exact g.backed.live j hj⟩

theorem Mirrors.load (u : Mirrors r k s) (n : Nat) (g : Readable s a (n/8)) :
    memLoad (r.state k).cpu.external a n = memLoad s.ram a n :=
  load_eq _ _ _ _ fun j hj => u.mem _ (g.covered j hj)

theorem Mirrors.writeOk (u : Mirrors r k s) (g : WritableBytes s a bits P) :
    Writable (r.state k).cpu.external a bits := by
  have hi := g.hi
  refine ⟨u.backed ⟨g.backed,fun j hj => .inl (by rw [g.backed.addr hj]; omega)⟩,?_⟩
  intro j hj hit
  have eq := g.backed.addr hj
  have lo : 0x1a00000 ≤ (a + BitVec.ofNat 64 j).toNat := hit.1
  omega

theorem Mirrors.cell (u : Mirrors r k s) (c : Cell s.ram a) : Cell (r.state k).cpu.external a := by
  refine ⟨c.lo,c.hi,?_⟩
  intro j hj
  have hi := c.hi
  rw [u.mem _ (.inl (by rw [Pipes.small_add (by omega)]; omega))]
  exact c.live j hj

theorem Mirrors.top (u : Mirrors r k s) (c : Cell s.ram a) :
    Contains (r.state k).cpu.external a (memLoad s.ram a 64) := by
  refine ⟨u.cell c,load_eq _ _ _ _ ?_⟩
  intro j hj
  have hi := c.hi
  exact u.mem _ (.inl (by rw [Pipes.small_add (by omega)]; omega))

theorem Mirrors.cond (u : Mirrors r k s) (g : s.test = ccid) (ne : ccid ≠ 0) :
    cc (stage r k) ccid = s.bit := by
  subst ccid
  exact u.flag ne

theorem Mirrors.ne (u : Mirrors r k s) (g : s.test = 4) :
    cc (stage r k) 5 = !s.bit := by
  rw [cc,condHolds_5,←condHolds_4,←cc,u.cond g (by decide)]

def Done (r : KernelRun) (k : Nat) (root : Word) (P : Word → Prop) (s : View) : Prop :=
  Reached r (k+1) root s.pc ∧ Mirrors r (k+1) s ∧ Flow r k (k+1) P

structure Site where
  pc : Word
  step : View → View
  guard : View → (Word → Prop) → Prop
  sound : ∀ {r : KernelRun} {k : Nat} {root : Word} {P : Word → Prop} {s : View},
    Ordinary r → Reached r k root pc → Direct.Mapped r k root → Mirrors r k s →
    guard s P → Done r k root P (step s)

theorem Mirrors.same (u : Mirrors r k s) (st : Still r k l) :
    ∀ x, Protected x → (r.state l).cpu.external[x]? = s.ram[x]? :=
  fun x hx => ((Flow.plain (P := fun _ => False) st).frame x hx id).trans (u.mem x hx)

theorem Mirrors.update (u : Mirrors r k s) (h : Changed r k root q j x) (eq : x = y) :
    ∀ d, reg (stage r (k+1)) d = put s.g j y d := by
  intro d
  by_cases ne : d = j
  · subst d; rw [put,ite_eq_left rfl,h.val,eq]
  · rw [put,ite_eq_right ne,h.other d ne,u.regs]

theorem Mirrors.change (u : Mirrors r k s) (h : Changed r k root q j x) (eq : x = y) :
    Done r k root P (s.set q j y) :=
  ⟨h.dest,⟨u.update h eq,u.same h.still,fun bad => False.elim (bad rfl)⟩,.plain h.still⟩

theorem Mirrors.keep (u : Mirrors r k s) (h : Retained r k root q) :
    Done r k root P (s.go q) :=
  ⟨h.dest,⟨fun j => (h.regs j).trans (u.regs j),u.same h.still,fun bad => False.elim (bad rfl)⟩,
    .plain h.still⟩

theorem signal (h : Done r k root P s) (f : cc (stage r (k+1)) ccid = b) :
    Done r k root P (s.signal ccid b) := ⟨h.1,⟨h.2.1.regs,h.2.1.mem,fun _ => f⟩,h.2.2⟩

theorem Mirrors.pop (u : Mirrors r k s)
    (h : Popped r k root q (s.g 4) j (memLoad s.ram (s.g 4) 64)) :
    Done r k root P (s.pop q j) := by
  refine ⟨h.dest,⟨?_,u.same h.still,fun bad => False.elim (bad rfl)⟩,.plain h.still⟩
  intro d
  change reg (stage r (k+1)) d = put (put s.g j _) 4 _ d
  by_cases sp' : d = 4
  · subst d; rw [put,ite_eq_left rfl,h.ptr]
  · rw [put,ite_eq_right sp']
    by_cases eq : d = j
    · subst d; rw [put,ite_eq_left rfl,h.val]
    · rw [put,ite_eq_right eq,h.regs d eq sp',u.regs]

theorem Mirrors.push (u : Mirrors r k s) (g : StackSlot s P)
    (h : Pushed r k root q (s.g 4 - 8) x) (eq : x = y) :
    Done r k root P (s.push q y) := by
  subst x
  let a := s.g 4 - 8
  have hi : a.toNat + 8 ≤ 0x1600000 := g.cell.hi
  have lo : 0x1200000 ≤ a.toNat := g.cell.lo
  have post (z : Word) (hz : Protected z) :
      (r.state (k+1)).cpu.external[z]? = (memStore (r.state k).cpu.external a y)[z]? := by
    rcases hz with hz | hz
    · exact h.store z hz
    rw [h.high.ram _ hz]
    symm
    apply memStore_getElem?_of_ne
    intro j hj eq'
    have eq := Pipes.small_add (a := a) (i := j) (by omega)
    rw [eq'] at eq
    unfold remoteByte at hz
    omega
  refine ⟨h.dest,⟨?_,fun z hz => (post z hz).trans (Refine.memStore_getElem?_congr _ _ (.inr (u.mem z hz))),
    fun bad => False.elim (bad rfl)⟩,⟨by omega,h.over.quiet,h.high.fixed,
      fun t ht ht' z hz _ => h.over.static t ht ht' z hz,?_,?_⟩⟩
  · intro d
    change reg (stage r (k+1)) d = put s.g 4 _ d
    by_cases e : d = 4
    · subst d; rw [put,ite_eq_left rfl,h.ptr]
    · rw [put,ite_eq_right e,h.regs d e,u.regs]
  · intro z hz miss
    rw [post z hz]
    exact memStore_getElem?_of_ne _ _ _ _ fun j hj e => miss (e ▸ g.mask j hj)
  · intro z hz live
    rw [post z hz]
    exact memStore_isSome _ _ _ _ live

theorem Mirrors.store (u : Mirrors r k s) (g : WritableBytes s a (bits / 8) P)
    {t : Cpu} {v w : BitVec bits} (o : Ordinary r) (covered : r.Covered k)
    (st : @Store (binding r k) root (stage r k) t q a bits v) (eq : v = w) :
    Done r k root P (s.write q a w) := by
  subst v
  letI := binding r k
  have eff : EffectAt r k root t q a w := st.toWriteEdge
  have step : quietResult r k t := eff.processor o.booted
  have post (z : Word) (hz : Protected z) :
      (r.state (k+1)).cpu.external[z]? = (memStore (r.state k).cpu.external a w)[z]? := by
    rw [Device.outside o.booted covered (congrArg Prod.fst step) hz.excluded]
    change t.external.ram[z]? = _
    rw [eff.ram,stage_ram]
  have frame (z : Word) (hz : Protected z) (miss : ¬ P z) :
      (r.state (k+1)).cpu.external[z]? = (r.state k).cpu.external[z]? := by
    rw [post z hz]
    exact memStore_getElem?_of_ne _ _ _ _ fun j hj e => miss (e ▸ g.mask j hj)
  refine ⟨step.atNext o st.ready st.pc covered,⟨?_,fun z hz =>
    (post z hz).trans (Refine.memStore_getElem?_congr _ _ (.inr (u.mem z hz))),
    fun bad => False.elim (bad rfl)⟩,⟨by omega,?_,(eff.held o covered g.hi).fixed,?_,frame,?_⟩⟩
  · intro d
    rw [step.next o]
    exact (st.regs d).trans (u.regs d)
  · intro t h h'
    rw [show t = k by omega]
    exact eff.noIssue o.booted g.hi
  · intro t h h' z hz
    rw [show t = k by omega]
    exact frame z (.inl (by omega))
  · intro z hz live
    rw [post z hz]
    exact memStore_isSome _ _ _ _ live

theorem carry {v : View} (u : Mirrors r k s) (h : Done r k root P v)
    (eq : flags (stage r (k+1)) = flags (stage r k)) :
    Done r k root P (v.signal s.test s.bit) := by
  refine ⟨h.1,⟨h.2.1.regs,h.2.1.mem,?_⟩,h.2.2⟩
  intro ne
  change cc (stage r (k+1)) s.test = s.bit
  rw [cc,eq]
  exact u.flag ne

theorem Mirrors.upper (u : Mirrors r k s) (ok : Direct.Upper s.ram x) :
    Direct.Upper (r.state k).cpu.external x :=
  ⟨ok.lo,ok.hi,by rw [u.mem x (.inr (.inr ok.lo))]; exact ok.live⟩

theorem Mirrors.highRead (u : Mirrors r k s) (ok : Direct.Upper s.ram x) :
    memLoad (r.state k).cpu.external x 8 = memLoad s.ram x 8 := by
  refine load_eq _ _ _ _ ?_
  intro i lt
  rw [show i = 0 by change i < 1 at lt; omega,show x + BitVec.ofNat 64 0 = x by simp]
  exact u.mem x (.inr (.inr ok.lo))

def locked (P : Word → Prop) (a : Word) : Prop := P a ∧ ¬ TableBytes c6iMetalLayout a

end Code
end RamfsPath
end JobChannel.HTTPS.Agent.Low
