import Harness.Proofs.RamfsStringSites
import Harness.Proofs.RamfsMutBytes
import Harness.Proofs.FdConfinement
import Harness.Proofs.TransferMemcpyOps
import X86Proofs.Refine.Field
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.MR.Triple
import X86Proofs.Instructions.And.Generated.R8Imm8.Triple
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
import X86Proofs.Instructions.Inc.Generated.M.Triple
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
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Not.Generated.R.Triple
import X86Proofs.Instructions.Or.Generated.Imm32.Triple
import X86Proofs.Instructions.Or.Generated.MR.Triple
import X86Proofs.Instructions.Or.Generated.RM.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Rol.Generated.Cl.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shl.Generated.Cl.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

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
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Transfer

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

theorem Mirrors.backed (u : Mirrors r k s) (g : Readable s a bits) :
    Backed (r.state k).cpu.external a bits :=
  ⟨g.backed.lo,g.backed.hi,fun j hj => by rw [u.mem _ (g.covered j hj)]; exact g.backed.live j hj⟩

theorem Mirrors.load (u : Mirrors r k s) (n : Nat) (g : Readable s a (n/8)) :
    memLoad (r.state k).cpu.external a n = memLoad s.ram a n :=
  memLoad_eq_of_bytes _ _ _ _ fun j hj => u.mem _ (g.covered j hj)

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
  refine ⟨u.cell c,memLoad_eq_of_bytes _ _ _ _ ?_⟩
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

theorem WritableBytes.readable (g : WritableBytes s a bits P) : Readable s a bits := by
  refine ⟨g.backed,?_⟩
  intro i hi
  have := g.hi
  exact .inl (by rw [g.backed.addr hi]; omega)

theorem Mirrors.ns (u : Mirrors r k s) (g : s.test = 8) :
    cc (stage r k) 9 = !s.bit := by
  rw [←u.cond g (by decide)]
  rfl

theorem Mirrors.upper (u : Mirrors r k s) (ok : Direct.Upper s.ram x) :
    Direct.Upper (r.state k).cpu.external x :=
  ⟨ok.lo,ok.hi,by rw [u.mem x (.inr (.inr ok.lo))]; exact ok.live⟩

def locked (P : Word → Prop) (a : Word) : Prop := P a ∧ ¬ TableBytes c6iMetalLayout a

def i202160 : Site where
  pc := 0x202160
  step := fun s => s.push 0x202161 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b202160) (u.regs _)

def i202161 : Site where
  pc := 0x202161
  step := fun s => s.set 0x202164 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202164
      (mov_r64_r64_effect_step 0x202161 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x202161 0x48 0xe5 (by decide) (by decide))
      h.pc b202161 rfl rfl
    have z : Changed r k root 0x202164 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202164 : Site where
  pc := 0x202164
  step := fun s => s.set 0x202167 1 (((s.g 7 + 0xffffffffffffffff).setWidth 32).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202167
      (lea_r32_effect_step 0x202164 1 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))
      (lea_r32_effect_exact 0x202164 1 (.base 7 (.d8 0xff)) (by decide) (by decide) (by decide))
      h.pc b202164 rfl rfl
    have z : Changed r k root 0x202167 1 (((reg (stage r k) 7 + 0xffffffffffffffff).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202167 : Site where
  pc := 0x202167
  step := fun s => s.set 0x202169 0 ((((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202169
      (mov_r32_r32_effect_step 0x202167 0xf0 (by decide))
      (mov_r32_r32_effect_exact 0x202167 0xf0 (by decide))
      h.pc b202167 rfl rfl
    have z : Changed r k root 0x202169 0 ((((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202169 : Site where
  pc := 0x202169
  step := fun s => s.set 0x202170 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202170
      (imul_r64_r64_imm32_effect_step 0x202169 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x202169 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b202169 rfl rfl
    have z : Changed r k root 0x202170 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202170 : Site where
  pc := 0x202170
  step := fun s => s.set 0x202177 8 ((s.g 0 + 0x222b00))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202177
      (lea_r64_effect_step 0x202170 0x4c (by decide) 0 (.base 0 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x202170 0x4c (by decide) 0 (.base 0 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      h.pc b202170 rfl rfl
    have z : Changed r k root 0x202177 8 ((reg (stage r k) 0 + 0x222b00)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202177 : Site where
  pc := 0x202177
  step := fun s => s.set 0x20217d 9 (((0x211d60#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20217d
      (mov_r32_imm32_rex_effect_step 0x202177 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x211d60)
      (mov_r32_imm32_rex_effect_exact 0x202177 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x211d60)
      h.pc b202177 rfl rfl
    have z : Changed r k root 0x20217d 9 (((0x211d60#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20217d : Site where
  pc := 0x20217d
  step := fun s => s.set 0x202180 10 ((((s.g 10).setWidth 32) ^^^ ((s.g 10).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202180
      (xor_r32_r32_rex_effect_step 0x20217d 0x45 0xd2 (by decide) (by decide))
      (xor_r32_r32_rex_effect_exact 0x20217d 0x45 0xd2 (by decide) (by decide))
      h.pc b20217d rfl rfl
    have z : Changed r k root 0x202180 10 ((((reg (stage r k) 10).setWidth 32) ^^^ ((reg (stage r k) 10).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202180 : Site where
  pc := 0x202180
  step := fun s => s.set 0x202183 11 (((memLoad s.ram (s.g 9 + 0x0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 9 + 0x0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 9 .none).addr (stage r k) 0x202183 = s.g 9 + 0x0 := by
      change reg (stage r k) 9 + 0x0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x202183
      (mov_r32_m32_effect_step_data 0x202180 0x45 (by decide) 3 (.base 9 .none) (by decide) (by decide) (by decide))
      (mov_r32_m32_effect_exact_data 0x202180 0x45 (by decide) 3 (.base 9 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b202180 rfl rfl
    have z : Changed r k root 0x202183 11 (((memLoad (stage r k).external ((AddrMode.base 9 .none).addr (stage r k) 0x202183) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i202183 : Site where
  pc := 0x202183
  step := fun s => (s.go 0x202186).signal 4 (((((s.g 11).setWidth 32) &&& ((s.g 11).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202186
      (test_r32_r32_rex_effect_step 0x202183 0x45 0xdb (by decide) (by decide))
      (test_r32_r32_rex_effect_exact 0x202183 0x45 0xdb (by decide) (by decide))
      h.pc b202183 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 11).setWidth 32) &&& ((reg (stage r k) 11).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i202186 : Site where
  pc := 0x202186
  step := fun s => s.go (if (!s.bit) then 0x2021c0 else 0x202188)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x38 (!s.bit) (u.ne g) b202186 (by decide))

def i202188 : Site where
  pc := 0x202188
  step := fun s => s.write 0x20218f (s.g 9 + 0x0) (0x1#32)
  guard := fun s P => WritableBytes s (s.g 9 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 9 .none).addr (stage r k) 0x20218f = s.g 9 + 0x0 := by
      change reg (stage r k) 9 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20218f (0x1#32) wr
      (mov_m32_imm32_rex_effect_step_data 0x202188 0x41 (by decide) (.base 9 .none) (by decide) (by decide) (by decide) 0x1)
      (mov_m32_imm32_rex_effect_exact_data 0x202188 0x41 (by decide) (.base 9 .none) (by decide) (by decide) (by decide) 0x1)
      ⟨h.pc,wr.valid root⟩ b202188 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i20218f : Site where
  pc := 0x20218f
  step := fun s => s.write 0x202193 (s.g 9 + 0x4) ((s.g 7).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 9 + 0x4) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 9 (.d8 0x4)).addr (stage r k) 0x202193 = s.g 9 + 0x4 := by
      change reg (stage r k) 9 + 0x4 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x202193 ((reg (stage r k) 7).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x20218f 0x41 (by decide) 7 (.base 9 (.d8 0x4)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x20218f 0x41 (by decide) 7 (.base 9 (.d8 0x4)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20218f (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i202193 : Site where
  pc := 0x202193
  step := fun s => s.write 0x202197 (s.g 9 + 0x8) ((s.g 6).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 9 + 0x8) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 9 (.d8 0x8)).addr (stage r k) 0x202197 = s.g 9 + 0x8 := by
      change reg (stage r k) 9 + 0x8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x202197 ((reg (stage r k) 6).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x202193 0x41 (by decide) 6 (.base 9 (.d8 0x8)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x202193 0x41 (by decide) 6 (.base 9 (.d8 0x8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b202193 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i202197 : Site where
  pc := 0x202197
  step := fun s => s.write 0x20219b (s.g 9 + 0xc) ((s.g 2).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 9 + 0xc) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 9 (.d8 0xc)).addr (stage r k) 0x20219b = s.g 9 + 0xc := by
      change reg (stage r k) 9 + 0xc = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20219b ((reg (stage r k) 2).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x202197 0x41 (by decide) 2 (.base 9 (.d8 0xc)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x202197 0x41 (by decide) 2 (.base 9 (.d8 0xc)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b202197 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20219b : Site where
  pc := 0x20219b
  step := fun s => s.write 0x2021a3 (s.g 9 + 0x10) (0x0#64)
  guard := fun s P => WritableBytes s (s.g 9 + 0x10) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 9 (.d8 0x10)).addr (stage r k) 0x2021a3 = s.g 9 + 0x10 := by
      change reg (stage r k) 9 + 0x10 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2021a3 (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x20219b 0x49 (by decide) (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x20219b 0x49 (by decide) (.base 9 (.d8 0x10)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b20219b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i2021a3 : Site where
  pc := 0x2021a3
  step := fun s => s.set 0x2021a6 0 ((s.g 10))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021a6
      (mov_r64_r64_effect_step 0x2021a3 0x4c 0xd0 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2021a3 0x4c 0xd0 (by decide) (by decide))
      h.pc b2021a3 rfl rfl
    have z : Changed r k root 0x2021a6 0 ((reg (stage r k) 10)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2021a6 : Site where
  pc := 0x2021a6
  step := fun s => (s.go 0x2021a9).signal 7 (condHolds 7 (cmpSpec ((s.g 1).setWidth 32) (0x1#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021a9
      (cmp_r32_imm8_effect_step 0x2021a6 0xf9 0x1 (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x2021a6 0xf9 0x1 (by decide) (by decide))
      h.pc b2021a6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0x1#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2021a9 : Site where
  pc := 0x2021a9
  step := fun s => s.go (if s.bit then 0x2021c0 else 0x2021ab)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0x15 s.bit (u.cond g (by decide)) b2021a9 (by decide))

def i2021ab : Site where
  pc := 0x2021ab
  step := fun s => s.write 0x2021ae (s.g 8 + 0x0) ((memLoad s.ram (s.g 8 + 0x0) 32) + 1)
  guard := fun s P => WritableBytes s (s.g 8 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 8 .none).addr (stage r k) 0x2021ae = s.g 8 + 0x0 := by
      change reg (stage r k) 8 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2021ae (memLoad (stage r k).external ((AddrMode.base 8 .none).addr (stage r k) 0x2021ae) 32 + 1) wr
      (inc_m32_rex_effect_step_data 0x2021ab 0x41 (by decide) (.base 8 .none) (by decide) (by decide) (by decide))
      (inc_m32_rex_effect_exact_data 0x2021ab 0x41 (by decide) (.base 8 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root,wr.toBacked⟩ b2021ab (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp)
    rw [Backed.load (n := 32) wr.toBacked,stage_ram,addr] at st
    exact u.store g o h.covered st (by rw [u.load 32 g.readable])

def i2021ae : Site where
  pc := 0x2021ae
  step := fun s => s.set 0x2021b1 0 ((s.g 10))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021b1
      (mov_r64_r64_effect_step 0x2021ae 0x4c 0xd0 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2021ae 0x4c 0xd0 (by decide) (by decide))
      h.pc b2021ae rfl rfl
    have z : Changed r k root 0x2021b1 0 ((reg (stage r k) 10)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2021b1 : Site where
  pc := 0x2021b1
  step := fun s => s.go 0x2021c0
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021c0
      (nop_m_effect_step 0x2021b1 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x2021b1 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b2021b1 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i2021c0 : Site where
  pc := 0x2021c0
  step := fun s => (s.go 0x2021c3).signal 4 (((((s.g 11).setWidth 32) &&& ((s.g 11).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021c3
      (test_r32_r32_rex_effect_step 0x2021c0 0x45 0xdb (by decide) (by decide))
      (test_r32_r32_rex_effect_exact 0x2021c0 0x45 0xdb (by decide) (by decide))
      h.pc b2021c0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 11).setWidth 32) &&& ((reg (stage r k) 11).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2021c3 : Site where
  pc := 0x2021c3
  step := fun s => s.go (if s.bit then 0x2021dc else 0x2021c5)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x17 s.bit (u.cond g (by decide)) b2021c3 (by decide))

def i2021c5 : Site where
  pc := 0x2021c5
  step := fun s => s.set 0x2021c8 10 ((s.g 10) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021c8
      (inc_r64_effect_step 0x2021c5 0x49 0xc2 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x2021c5 0x49 0xc2 (by decide) (by decide) (by decide))
      h.pc b2021c5 rfl rfl
    have z : Changed r k root 0x2021c8 10 ((reg (stage r k) 10) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 10,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2021c8 : Site where
  pc := 0x2021c8
  step := fun s => s.set 0x2021cc 9 ((s.g 9) + (0x18#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021cc
      (add_r64_imm8_effect_step 0x2021c8 0x49 0xc1 0x18 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x2021c8 0x49 0xc1 0x18 (by decide) (by decide) (by decide))
      h.pc b2021c8 rfl rfl
    have z : Changed r k root 0x2021cc 9 ((reg (stage r k) 9) + (0x18#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2021cc : Site where
  pc := 0x2021cc
  step := fun s => (s.go 0x2021d3).signal 4 (condHolds 4 (cmpSpec (s.g 10) (0x80#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021d3
      (cmp_r64_imm32_effect_step 0x2021cc 0x49 0xfa 0x80 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x2021cc 0x49 0xfa 0x80 (by decide) (by decide) (by decide))
      h.pc b2021cc rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 10) (0x80#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2021d3 : Site where
  pc := 0x2021d3
  step := fun s => s.go (if (!s.bit) then 0x202180 else 0x2021d5)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xab (!s.bit) (u.ne g) b2021d3 (by decide))

def i2021d5 : Site where
  pc := 0x2021d5
  step := fun s => s.set 0x2021dc 0 ((0xffffffffffffffe8#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2021dc
      (mov_r64_imm32_effect_step 0x2021d5 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffe8)
      (mov_r64_imm32_effect_exact 0x2021d5 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffe8)
      h.pc b2021d5 rfl rfl
    have z : Changed r k root 0x2021dc 0 ((0xffffffffffffffe8#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i202120 : Site where
  pc := 0x202120
  step := fun s => s.push 0x202121 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b202120) (u.regs _)

def i202121 : Site where
  pc := 0x202121
  step := fun s => s.set 0x202124 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202124
      (mov_r64_r64_effect_step 0x202121 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x202121 0x48 0xe5 (by decide) (by decide))
      h.pc b202121 rfl rfl
    have z : Changed r k root 0x202124 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202124 : Site where
  pc := 0x202124
  step := fun s => s.set 0x20212b 0 ((0xffffffffffffffe8#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20212b
      (mov_r64_imm32_effect_step 0x202124 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffe8)
      (mov_r64_imm32_effect_exact 0x202124 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffe8)
      h.pc b202124 rfl rfl
    have z : Changed r k root 0x20212b 0 ((0xffffffffffffffe8#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20212b : Site where
  pc := 0x20212b
  step := fun s => (s.go 0x20212e).signal 7 (condHolds 7 (cmpSpec ((s.g 6).setWidth 32) (0x1f#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20212e
      (cmp_r32_imm8_effect_step 0x20212b 0xfe 0x1f (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x20212b 0xfe 0x1f (by decide) (by decide))
      h.pc b20212b rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) (0x1f#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20212e : Site where
  pc := 0x20212e
  step := fun s => s.go (if s.bit then 0x202153 else 0x202130)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0x23 s.bit (u.cond g (by decide)) b20212e (by decide))

def i202130 : Site where
  pc := 0x202130
  step := fun s => s.set 0x202132 1 ((((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202132
      (mov_r32_r32_effect_step 0x202130 0xf1 (by decide))
      (mov_r32_r32_effect_exact 0x202130 0xf1 (by decide))
      h.pc b202130 rfl rfl
    have z : Changed r k root 0x202132 1 ((((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202132 : Site where
  pc := 0x202132
  step := fun s => s.go 0x202140
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202140
      (nop_m_effect_step 0x202132 [0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x202132 [0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b202132 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i202140 : Site where
  pc := 0x202140
  step := fun s => (s.go 0x202149).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + (s.g 1 <<< 2) + 0x308) 16) (0x0#16)))
  guard := fun s _ => Readable s (s.g 7 + (s.g 1 <<< 2) + 0x308) 2
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 7 (some 1) 2 (.d32 0x308)).addr (stage r k) 0x202149 = s.g 7 + (s.g 1 <<< 2) + 0x308 := by
      change reg (stage r k) 7 + (reg (stage r k) 1 <<< 2) + 0x308 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x202149
      (cmp_m16_imm8_effect_step_data 0x202140 (.sib 7 (some 1) 2 (.d32 0x308)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m16_imm8_effect_exact_data 0x202140 (.sib 7 (some 1) 2 (.d32 0x308)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b202140 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.sib 7 (some 1) 2 (.d32 0x308)).addr (stage r k) 0x202149) 16) (0x0#16) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 16) rd,stage_ram,addr,u.load 16 g])

def i202149 : Site where
  pc := 0x202149
  step := fun s => s.go (if s.bit then 0x202155 else 0x20214b)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xa s.bit (u.cond g (by decide)) b202149 (by decide))

def i20214b : Site where
  pc := 0x20214b
  step := fun s => s.set 0x20214e 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20214e
      (inc_r64_effect_step 0x20214b 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20214b 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b20214b rfl rfl
    have z : Changed r k root 0x20214e 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20214e : Site where
  pc := 0x20214e
  step := fun s => (s.go 0x202151).signal 4 (condHolds 4 (cmpSpec ((s.g 1).setWidth 32) (0x20#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202151
      (cmp_r32_imm8_effect_step 0x20214e 0xf9 0x20 (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x20214e 0xf9 0x20 (by decide) (by decide))
      h.pc b20214e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0x20#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i202151 : Site where
  pc := 0x202151
  step := fun s => s.go (if (!s.bit) then 0x202140 else 0x202153)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xed (!s.bit) (u.ne g) b202151 (by decide))

def i202153 : Site where
  pc := 0x202153
  step := fun s => s.pop 0x202154 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b202153)

def i202154 : Site where
  pc := 0x202154
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b202154) rfl

def i202155 : Site where
  pc := 0x202155
  step := fun s => s.set 0x202158 0 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x202158
      (mov_r64_r64_effect_step 0x202155 0x48 0xc8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x202155 0x48 0xc8 (by decide) (by decide))
      h.pc b202155 rfl rfl
    have z : Changed r k root 0x202158 0 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i202158 : Site where
  pc := 0x202158
  step := fun s => s.pop 0x202159 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b202158)

def i202159 : Site where
  pc := 0x202159
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b202159) rfl

def i2037f0 : Site where
  pc := 0x2037f0
  step := fun s => s.push 0x2037f1 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b2037f0) (u.regs _)

def i2037f1 : Site where
  pc := 0x2037f1
  step := fun s => s.set 0x2037f4 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2037f4
      (mov_r64_r64_effect_step 0x2037f1 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2037f1 0x48 0xe5 (by decide) (by decide))
      h.pc b2037f1 rfl rfl
    have z : Changed r k root 0x2037f4 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2037f4 : Site where
  pc := 0x2037f4
  step := fun s => s.push 0x2037f6 (s.g 15)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x57 (by unfold PushOpcode; decide) b2037f4) (u.regs _)

def i2037f6 : Site where
  pc := 0x2037f6
  step := fun s => s.push 0x2037f8 (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b2037f6) (u.regs _)

def i2037f8 : Site where
  pc := 0x2037f8
  step := fun s => s.push 0x2037fa (s.g 13)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b2037f8) (u.regs _)

def i2037fa : Site where
  pc := 0x2037fa
  step := fun s => s.push 0x2037fc (s.g 12)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x54 (by unfold PushOpcode; decide) b2037fa) (u.regs _)

def i2037fc : Site where
  pc := 0x2037fc
  step := fun s => s.push 0x2037fd (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b2037fc) (u.regs _)

def i2037fd : Site where
  pc := 0x2037fd
  step := fun s => s.set 0x203801 4 ((s.g 4) - (0x18#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203801
      (sub_r64_imm8_effect_step 0x2037fd 0x48 0xec 0x18 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x2037fd 0x48 0xec 0x18 (by decide) (by decide) (by decide))
      h.pc b2037fd rfl rfl
    have z : Changed r k root 0x203801 4 ((reg (stage r k) 4) - (0x18#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203801 : Site where
  pc := 0x203801
  step := fun s => s.write 0x203805 (s.g 5 + 0xffffffffffffffc8) (s.g 7)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x203805 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203805 (reg (stage r k) 7) wr
      (mov_m64_r64_effect_step_data 0x203801 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203801 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203801 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203805 : Site where
  pc := 0x203805
  step := fun s => s.set 0x20380a 7 (((0x222ae0#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20380a
      (mov_r32_imm32_effect_step 0x203805 0xbf (by unfold MovImmOpcode; decide) 0x222ae0)
      (mov_r32_imm32_effect_exact 0x203805 0xbf (by unfold MovImmOpcode; decide) 0x222ae0)
      h.pc b203805 rfl rfl
    have z : Changed r k root 0x20380a 7 (((0x222ae0#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20380a : Site where
  pc := 0x20380a
  step := fun s => s.set 0x20380f 2 (((0x2068#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20380f
      (mov_r32_imm32_effect_step 0x20380a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      (mov_r32_imm32_effect_exact 0x20380a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      h.pc b20380a rfl rfl
    have z : Changed r k root 0x20380f 2 (((0x2068#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20380f : Site where
  pc := 0x20380f
  step := fun s => s.set 0x203811 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203811
      (xor_r32_r32_effect_step 0x20380f 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x20380f 0xf6 (by decide))
      h.pc b20380f rfl rfl
    have z : Changed r k root 0x203811 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203811 : Site where
  pc := 0x203811
  step := fun s => s.push 0x206ef0 0x203816
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x36da b203811 (by decide)) rfl

def i203816 : Site where
  pc := 0x203816
  step := fun s => s.write 0x203821 (0x222ae0) (0x1#64)
  guard := fun s P => WritableBytes s (0x222ae0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x1f2bf).addr (stage r k) 0x203821 = 0x222ae0 := by
      change 0x222ae0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203821 (0x1#64) wr
      (mov_m64_imm32_effect_step_data 0x203816 0x48 (by decide) (.rip 0x1f2bf) (by decide) (by decide) (by decide) 0x1)
      (mov_m64_imm32_effect_exact_data 0x203816 0x48 (by decide) (.rip 0x1f2bf) (by decide) (by decide) (by decide) 0x1)
      ⟨h.pc,wr.valid root⟩ b203816 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i203821 : Site where
  pc := 0x203821
  step := fun s => s.write 0x20382c (0x222af0) (0x41ed#64)
  guard := fun s P => WritableBytes s (0x222af0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x1f2c4).addr (stage r k) 0x20382c = 0x222af0 := by
      change 0x222af0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20382c (0x41ed#64) wr
      (mov_m64_imm32_effect_step_data 0x203821 0x48 (by decide) (.rip 0x1f2c4) (by decide) (by decide) (by decide) 0x41ed)
      (mov_m64_imm32_effect_exact_data 0x203821 0x48 (by decide) (.rip 0x1f2c4) (by decide) (by decide) (by decide) 0x41ed)
      ⟨h.pc,wr.valid root⟩ b203821 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i20382c : Site where
  pc := 0x20382c
  step := fun s => s.set 0x203836 0 ((0x100000000#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203836
      (mov_r64_imm64_effect_step 0x20382c 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x100000000)
      (mov_r64_imm64_effect_exact 0x20382c 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x100000000)
      h.pc b20382c rfl rfl
    have z : Changed r k root 0x203836 0 ((0x100000000#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203836 : Site where
  pc := 0x203836
  step := fun s => s.write 0x20383d (0x222af8) (s.g 0)
  guard := fun s P => WritableBytes s (0x222af8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x1f2bb).addr (stage r k) 0x20383d = 0x222af8 := by
      change 0x222af8 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20383d (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203836 0x48 (by decide) 0 (.rip 0x1f2bb) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203836 0x48 (by decide) 0 (.rip 0x1f2bb) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203836 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20383d : Site where
  pc := 0x20383d
  step := fun s => s.write 0x203848 (0x4292e0) (0x2#64)
  guard := fun s P => WritableBytes s (0x4292e0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x225a98).addr (stage r k) 0x203848 = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203848 (0x2#64) wr
      (mov_m64_imm32_effect_step_data 0x20383d 0x48 (by decide) (.rip 0x225a98) (by decide) (by decide) (by decide) 0x2)
      (mov_m64_imm32_effect_exact_data 0x20383d 0x48 (by decide) (.rip 0x225a98) (by decide) (by decide) (by decide) 0x2)
      ⟨h.pc,wr.valid root⟩ b20383d (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i203848 : Site where
  pc := 0x203848
  step := fun s => s.write 0x203853 (0x4292e8) (0x0#64)
  guard := fun s P => WritableBytes s (0x4292e8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x225a95).addr (stage r k) 0x203853 = 0x4292e8 := by
      change 0x4292e8 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203853 (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x203848 0x48 (by decide) (.rip 0x225a95) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x203848 0x48 (by decide) (.rip 0x225a95) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b203848 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i203853 : Site where
  pc := 0x203853
  step := fun s => s.set 0x203858 3 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203858
      (mov_r32_imm32_effect_step 0x203853 0xbb (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x203853 0xbb (by unfold MovImmOpcode; decide) 0x1)
      h.pc b203853 rfl rfl
    have z : Changed r k root 0x203858 3 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203858 : Site where
  pc := 0x203858
  step := fun s => s.set 0x20385e 15 (((0x224b70#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20385e
      (mov_r32_imm32_rex_effect_step 0x203858 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      (mov_r32_imm32_rex_effect_exact 0x203858 0x41 0xbf (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      h.pc b203858 rfl rfl
    have z : Changed r k root 0x20385e 15 (((0x224b70#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20385e : Site where
  pc := 0x20385e
  step := fun s => s.go 0x203860
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (Transfer.alignBytes o h b20385e)

def i203860 : Site where
  pc := 0x203860
  step := fun s => s.set 0x203867 13 (BitVec.ofInt 64 ((s.g 3).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203867
      (imul_r64_r64_imm32_effect_step 0x203860 0x4c (by decide) 0xeb (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x203860 0x4c (by decide) 0xeb (by decide) 0x2068)
      h.pc b203860 rfl rfl
    have z : Changed r k root 0x203867 13 (BitVec.ofInt 64 ((reg (stage r k) 3).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203867 : Site where
  pc := 0x203867
  step := fun s => s.set 0x20386e 12 ((memLoad s.ram (s.g 13 + 0x222ae0) 64))
  guard := fun s _ => Readable s (s.g 13 + 0x222ae0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222ae0)).addr (stage r k) 0x20386e = s.g 13 + 0x222ae0 := by
      change reg (stage r k) 13 + 0x222ae0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20386e
      (mov_r64_m64_effect_step_data 0x203867 0x4d (by decide) 4 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203867 0x4d (by decide) 4 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203867 rfl rfl
    have z : Changed r k root 0x20386e 12 ((memLoad (stage r k).external ((AddrMode.base 13 (.d32 0x222ae0)).addr (stage r k) 0x20386e) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20386e : Site where
  pc := 0x20386e
  step := fun s => (s.go 0x203871).signal 4 ((((s.g 12) &&& (s.g 12)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203871
      (test_r64_r64_effect_step 0x20386e 0x4d 0xe4 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x20386e 0x4d 0xe4 (by decide) (by decide))
      h.pc b20386e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 12) &&& (reg (stage r k) 12)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203871 : Site where
  pc := 0x203871
  step := fun s => s.go (if (!s.bit) then 0x2038df else 0x203873)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x6c (!s.bit) (u.ne g) b203871 (by decide))

def i203873 : Site where
  pc := 0x203873
  step := fun s => s.set 0x20387a 14 ((s.g 13 + 0x222ae0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20387a
      (lea_r64_effect_step 0x203873 0x4d (by decide) 6 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203873 0x4d (by decide) 6 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      h.pc b203873 rfl rfl
    have z : Changed r k root 0x20387a 14 ((reg (stage r k) 13 + 0x222ae0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20387a : Site where
  pc := 0x20387a
  step := fun s => s.set 0x20387f 2 (((0x2068#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20387f
      (mov_r32_imm32_effect_step 0x20387a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      (mov_r32_imm32_effect_exact 0x20387a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      h.pc b20387a rfl rfl
    have z : Changed r k root 0x20387f 2 (((0x2068#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20387f : Site where
  pc := 0x20387f
  step := fun s => s.set 0x203882 7 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203882
      (mov_r64_r64_effect_step 0x20387f 0x4c 0xf7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20387f 0x4c 0xf7 (by decide) (by decide))
      h.pc b20387f rfl rfl
    have z : Changed r k root 0x203882 7 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203882 : Site where
  pc := 0x203882
  step := fun s => s.set 0x203884 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203884
      (xor_r32_r32_effect_step 0x203882 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x203882 0xf6 (by decide))
      h.pc b203882 rfl rfl
    have z : Changed r k root 0x203884 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203884 : Site where
  pc := 0x203884
  step := fun s => s.push 0x206ef0 0x203889
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x3667 b203884 (by decide)) rfl

def i203889 : Site where
  pc := 0x203889
  step := fun s => s.set 0x203890 0 ((memLoad s.ram (0x4292e0) 64))
  guard := fun s _ => Readable s (0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x225a50).addr (stage r k) 0x203890 = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203890
      (mov_r64_m64_effect_step_data 0x203889 0x48 (by decide) 0 (.rip 0x225a50) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203889 0x48 (by decide) 0 (.rip 0x225a50) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203889 rfl rfl
    have z : Changed r k root 0x203890 0 ((memLoad (stage r k).external ((AddrMode.rip 0x225a50).addr (stage r k) 0x203890) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203890 : Site where
  pc := 0x203890
  step := fun s => s.write 0x203893 (s.g 14 + 0x0) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 14 + 0x0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 .none).addr (stage r k) 0x203893 = s.g 14 + 0x0 := by
      change reg (stage r k) 14 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203893 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203890 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203890 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203890 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203893 : Site where
  pc := 0x203893
  step := fun s => s.set 0x203896 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203896
      (inc_r64_effect_step 0x203893 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x203893 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b203893 rfl rfl
    have z : Changed r k root 0x203896 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203896 : Site where
  pc := 0x203896
  step := fun s => s.write 0x20389d (0x4292e0) (s.g 0)
  guard := fun s P => WritableBytes s (0x4292e0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x225a43).addr (stage r k) 0x20389d = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20389d (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203896 0x48 (by decide) 0 (.rip 0x225a43) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203896 0x48 (by decide) 0 (.rip 0x225a43) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203896 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20389d : Site where
  pc := 0x20389d
  step := fun s => s.write 0x2038a8 (s.g 13 + 0x222af0) (0x41ed#64)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222af0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222af0)).addr (stage r k) 0x2038a8 = s.g 13 + 0x222af0 := by
      change reg (stage r k) 13 + 0x222af0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2038a8 (0x41ed#64) wr
      (mov_m64_imm32_effect_step_data 0x20389d 0x49 (by decide) (.base 13 (.d32 0x222af0)) (by decide) (by decide) (by decide) 0x41ed)
      (mov_m64_imm32_effect_exact_data 0x20389d 0x49 (by decide) (.base 13 (.d32 0x222af0)) (by decide) (by decide) (by decide) 0x41ed)
      ⟨h.pc,wr.valid root⟩ b20389d (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i2038a8 : Site where
  pc := 0x2038a8
  step := fun s => s.set 0x2038b2 0 ((0x100000000#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2038b2
      (mov_r64_imm64_effect_step 0x2038a8 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x100000000)
      (mov_r64_imm64_effect_exact 0x2038a8 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x100000000)
      h.pc b2038a8 rfl rfl
    have z : Changed r k root 0x2038b2 0 ((0x100000000#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2038b2 : Site where
  pc := 0x2038b2
  step := fun s => s.write 0x2038b9 (s.g 13 + 0x222af8) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222af8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222af8)).addr (stage r k) 0x2038b9 = s.g 13 + 0x222af8 := by
      change reg (stage r k) 13 + 0x222af8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2038b9 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x2038b2 0x49 (by decide) 0 (.base 13 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2038b2 0x49 (by decide) 0 (.base 13 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2038b2 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2038b9 : Site where
  pc := 0x2038b9
  step := fun s => s.set 0x2038bb 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2038bb
      (xor_r32_r32_effect_step 0x2038b9 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x2038b9 0xc0 (by decide))
      h.pc b2038b9 rfl rfl
    have z : Changed r k root 0x2038bb 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2038bb : Site where
  pc := 0x2038bb
  step := fun s => s.go 0x2038c0
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2038c0
      (nop_m_effect_step 0x2038bb [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x2038bb [] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d8 0x0)) (by decide) (by decide) (by decide))
      h.pc b2038bb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i2038c0 : Site where
  pc := 0x2038c0
  step := fun s => s.set 0x2038c7 1 (((memLoad s.ram (s.g 0 + 0x20c020) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x20c020) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x20c020)).addr (stage r k) 0x2038c7 = s.g 0 + 0x20c020 := by
      change reg (stage r k) 0 + 0x20c020 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2038c7
      (movzx_r32_m8_effect_step_data 0x2038c0 1 (.base 0 (.d32 0x20c020)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x2038c0 1 (.base 0 (.d32 0x20c020)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2038c0 rfl rfl
    have z : Changed r k root 0x2038c7 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x20c020)).addr (stage r k) 0x2038c7) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i2038c7 : Site where
  pc := 0x2038c7
  step := fun s => s.write 0x2038cb (s.g 15 + (s.g 0 <<< 0) + 0x0) ((s.g 1).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 15 + (s.g 0 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 15 (some 0) 0 .none).addr (stage r k) 0x2038cb = s.g 15 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 15 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2038cb ((reg (stage r k) 1).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x2038c7 0x41 (by decide) 1 (.sib 15 (some 0) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x2038c7 0x41 (by decide) 1 (.sib 15 (some 0) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2038c7 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2038cb : Site where
  pc := 0x2038cb
  step := fun s => s.set 0x2038ce 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2038ce
      (inc_r64_effect_step 0x2038cb 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x2038cb 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b2038cb rfl rfl
    have z : Changed r k root 0x2038ce 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2038ce : Site where
  pc := 0x2038ce
  step := fun s => (s.go 0x2038d2).signal 4 (condHolds 4 (cmpSpec (s.g 0) (0x6#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2038d2
      (cmp_r64_imm8_effect_step 0x2038ce 0x48 0xf8 0x6 (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x2038ce 0x48 0xf8 0x6 (by decide) (by decide) (by decide))
      h.pc b2038ce rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 0) (0x6#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2038d2 : Site where
  pc := 0x2038d2
  step := fun s => s.go (if (!s.bit) then 0x2038c0 else 0x2038d4)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xec (!s.bit) (u.ne g) b2038d2 (by decide))

def i2038d4 : Site where
  pc := 0x2038d4
  step := fun s => s.write 0x2038dc (s.g 13 + 0x222b0e) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222b0e) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222b0e)).addr (stage r k) 0x2038dc = s.g 13 + 0x222b0e := by
      change reg (stage r k) 13 + 0x222b0e = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2038dc (0x0#8) wr
      (mov_m8_imm8_rex_effect_step_data 0x2038d4 0x41 (by decide) (.base 13 (.d32 0x222b0e)) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_rex_effect_exact_data 0x2038d4 0x41 (by decide) (.base 13 (.d32 0x222b0e)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b2038d4 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8RexEffect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i2038dc : Site where
  pc := 0x2038dc
  step := fun s => s.set 0x2038df 2 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2038df
      (mov_r64_r64_effect_step 0x2038dc 0x48 0xda (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2038dc 0x48 0xda (by decide) (by decide))
      h.pc b2038dc rfl rfl
    have z : Changed r k root 0x2038df 2 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2038df : Site where
  pc := 0x2038df
  step := fun s => (s.go 0x2038e2).signal 4 ((((s.g 12) &&& (s.g 12)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2038e2
      (test_r64_r64_effect_step 0x2038df 0x4d 0xe4 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2038df 0x4d 0xe4 (by decide) (by decide))
      h.pc b2038df rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 12) &&& (reg (stage r k) 12)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2038e2 : Site where
  pc := 0x2038e2
  step := fun s => s.go (if s.bit then 0x203902 else 0x2038e4)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x1e s.bit (u.cond g (by decide)) b2038e2 (by decide))

def i203902 : Site where
  pc := 0x203902
  step := fun s => (s.go 0x203905).signal 8 (((s.g 2) &&& (s.g 2)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203905
      (test_r64_r64_effect_step 0x203902 0x48 0xd2 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203902 0x48 0xd2 (by decide) (by decide))
      h.pc b203902 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 2) &&& (reg (stage r k) 2)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i203905 : Site where
  pc := 0x203905
  step := fun s => s.go (if s.bit then 0x203b50 else 0x20390b)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 8 0x245 s.bit (u.cond g (by decide)) b203905 (by decide))

def i20390b : Site where
  pc := 0x20390b
  step := fun s => s.set 0x203912 6 ((0xffffffffffffffe4#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203912
      (mov_r64_imm32_effect_step 0x20390b 0x48 0xc6 (by decide) (by decide) (by decide) 0xffffffe4)
      (mov_r64_imm32_effect_exact 0x20390b 0x48 0xc6 (by decide) (by decide) (by decide) 0xffffffe4)
      h.pc b20390b rfl rfl
    have z : Changed r k root 0x203912 6 ((0xffffffffffffffe4#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203912 : Site where
  pc := 0x203912
  step := fun s => (s.go 0x20391a).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (0x4292e0) 64) (0xffffffffffffffff#64)))
  guard := fun s _ => Readable s (0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x2259c6).addr (stage r k) 0x20391a = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20391a
      (cmp_m64_imm8_effect_step_data 0x203912 0x48 (by decide) (.rip 0x2259c6) (by decide) (by decide) (by decide) 0xff)
      (cmp_m64_imm8_effect_exact_data 0x203912 0x48 (by decide) (.rip 0x2259c6) (by decide) (by decide) (by decide) 0xff)
      ⟨h.pc,rd.limit,rd⟩ b203912 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip 0x2259c6).addr (stage r k) 0x20391a) 64) (0xffffffffffffffff#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20391a : Site where
  pc := 0x20391a
  step := fun s => s.go (if s.bit then 0x2039d7 else 0x203920)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xb7 s.bit (u.cond g (by decide)) b20391a (by decide))

def i203920 : Site where
  pc := 0x203920
  step := fun s => s.set 0x203925 3 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203925
      (mov_r32_imm32_effect_step 0x203920 0xbb (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x203920 0xbb (by unfold MovImmOpcode; decide) 0x1)
      h.pc b203920 rfl rfl
    have z : Changed r k root 0x203925 3 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203925 : Site where
  pc := 0x203925
  step := fun s => s.set 0x20392b 12 (((0x224b70#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20392b
      (mov_r32_imm32_rex_effect_step 0x203925 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      (mov_r32_imm32_rex_effect_exact 0x203925 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      h.pc b203925 rfl rfl
    have z : Changed r k root 0x20392b 12 (((0x224b70#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20392b : Site where
  pc := 0x20392b
  step := fun s => s.write 0x20392f (s.g 5 + 0xffffffffffffffd0) (s.g 2)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x20392f = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20392f (reg (stage r k) 2) wr
      (mov_m64_r64_effect_step_data 0x20392b 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x20392b 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20392b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20392f : Site where
  pc := 0x20392f
  step := fun s => s.go 0x203930
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203930
      (nop_effect_step 0x20392f)
      (nop_effect_exact 0x20392f)
      h.pc b20392f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i203930 : Site where
  pc := 0x203930
  step := fun s => s.set 0x203937 13 (BitVec.ofInt 64 ((s.g 3).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203937
      (imul_r64_r64_imm32_effect_step 0x203930 0x4c (by decide) 0xeb (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x203930 0x4c (by decide) 0xeb (by decide) 0x2068)
      h.pc b203930 rfl rfl
    have z : Changed r k root 0x203937 13 (BitVec.ofInt 64 ((reg (stage r k) 3).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203937 : Site where
  pc := 0x203937
  step := fun s => s.set 0x20393e 15 ((memLoad s.ram (s.g 13 + 0x222ae0) 64))
  guard := fun s _ => Readable s (s.g 13 + 0x222ae0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222ae0)).addr (stage r k) 0x20393e = s.g 13 + 0x222ae0 := by
      change reg (stage r k) 13 + 0x222ae0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20393e
      (mov_r64_m64_effect_step_data 0x203937 0x4d (by decide) 7 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203937 0x4d (by decide) 7 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203937 rfl rfl
    have z : Changed r k root 0x20393e 15 ((memLoad (stage r k).external ((AddrMode.base 13 (.d32 0x222ae0)).addr (stage r k) 0x20393e) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20393e : Site where
  pc := 0x20393e
  step := fun s => (s.go 0x203941).signal 4 ((((s.g 15) &&& (s.g 15)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203941
      (test_r64_r64_effect_step 0x20393e 0x4d 0xff (by decide) (by decide))
      (test_r64_r64_effect_exact 0x20393e 0x4d 0xff (by decide) (by decide))
      h.pc b20393e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 15) &&& (reg (stage r k) 15)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203941 : Site where
  pc := 0x203941
  step := fun s => s.go (if (!s.bit) then 0x2039af else 0x203943)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x6c (!s.bit) (u.ne g) b203941 (by decide))

def i203943 : Site where
  pc := 0x203943
  step := fun s => s.set 0x20394a 14 ((s.g 13 + 0x222ae0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20394a
      (lea_r64_effect_step 0x203943 0x4d (by decide) 6 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203943 0x4d (by decide) 6 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      h.pc b203943 rfl rfl
    have z : Changed r k root 0x20394a 14 ((reg (stage r k) 13 + 0x222ae0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20394a : Site where
  pc := 0x20394a
  step := fun s => s.set 0x20394f 2 (((0x2068#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20394f
      (mov_r32_imm32_effect_step 0x20394a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      (mov_r32_imm32_effect_exact 0x20394a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      h.pc b20394a rfl rfl
    have z : Changed r k root 0x20394f 2 (((0x2068#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20394f : Site where
  pc := 0x20394f
  step := fun s => s.set 0x203952 7 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203952
      (mov_r64_r64_effect_step 0x20394f 0x4c 0xf7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20394f 0x4c 0xf7 (by decide) (by decide))
      h.pc b20394f rfl rfl
    have z : Changed r k root 0x203952 7 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203952 : Site where
  pc := 0x203952
  step := fun s => s.set 0x203954 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203954
      (xor_r32_r32_effect_step 0x203952 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x203952 0xf6 (by decide))
      h.pc b203952 rfl rfl
    have z : Changed r k root 0x203954 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203954 : Site where
  pc := 0x203954
  step := fun s => s.push 0x206ef0 0x203959
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x3597 b203954 (by decide)) rfl

def i203959 : Site where
  pc := 0x203959
  step := fun s => s.set 0x20395d 2 ((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x20395d = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20395d
      (mov_r64_m64_effect_step_data 0x203959 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203959 0x48 (by decide) 2 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203959 rfl rfl
    have z : Changed r k root 0x20395d 2 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x20395d) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i20395d : Site where
  pc := 0x20395d
  step := fun s => s.set 0x203964 0 ((memLoad s.ram (0x4292e0) 64))
  guard := fun s _ => Readable s (0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x22597c).addr (stage r k) 0x203964 = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203964
      (mov_r64_m64_effect_step_data 0x20395d 0x48 (by decide) 0 (.rip 0x22597c) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x20395d 0x48 (by decide) 0 (.rip 0x22597c) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20395d rfl rfl
    have z : Changed r k root 0x203964 0 ((memLoad (stage r k).external ((AddrMode.rip 0x22597c).addr (stage r k) 0x203964) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203964 : Site where
  pc := 0x203964
  step := fun s => s.write 0x203967 (s.g 14 + 0x0) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 14 + 0x0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 .none).addr (stage r k) 0x203967 = s.g 14 + 0x0 := by
      change reg (stage r k) 14 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203967 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203964 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203964 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203964 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203967 : Site where
  pc := 0x203967
  step := fun s => s.set 0x20396a 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20396a
      (inc_r64_effect_step 0x203967 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x203967 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b203967 rfl rfl
    have z : Changed r k root 0x20396a 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20396a : Site where
  pc := 0x20396a
  step := fun s => s.write 0x203971 (0x4292e0) (s.g 0)
  guard := fun s P => WritableBytes s (0x4292e0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x22596f).addr (stage r k) 0x203971 = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203971 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x20396a 0x48 (by decide) 0 (.rip 0x22596f) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x20396a 0x48 (by decide) 0 (.rip 0x22596f) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20396a (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203971 : Site where
  pc := 0x203971
  step := fun s => s.write 0x20397c (s.g 13 + 0x222af0) (0x8100#64)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222af0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222af0)).addr (stage r k) 0x20397c = s.g 13 + 0x222af0 := by
      change reg (stage r k) 13 + 0x222af0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20397c (0x8100#64) wr
      (mov_m64_imm32_effect_step_data 0x203971 0x49 (by decide) (.base 13 (.d32 0x222af0)) (by decide) (by decide) (by decide) 0x8100)
      (mov_m64_imm32_effect_exact_data 0x203971 0x49 (by decide) (.base 13 (.d32 0x222af0)) (by decide) (by decide) (by decide) 0x8100)
      ⟨h.pc,wr.valid root⟩ b203971 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i20397c : Site where
  pc := 0x20397c
  step := fun s => s.write 0x203983 (s.g 13 + 0x222af8) ((s.g 2).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222af8) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222af8)).addr (stage r k) 0x203983 = s.g 13 + 0x222af8 := by
      change reg (stage r k) 13 + 0x222af8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203983 ((reg (stage r k) 2).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x20397c 0x41 (by decide) 2 (.base 13 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x20397c 0x41 (by decide) 2 (.base 13 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b20397c (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203983 : Site where
  pc := 0x203983
  step := fun s => s.write 0x20398e (s.g 13 + 0x222afc) (0x1#32)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222afc) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222afc)).addr (stage r k) 0x20398e = s.g 13 + 0x222afc := by
      change reg (stage r k) 13 + 0x222afc = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20398e (0x1#32) wr
      (mov_m32_imm32_rex_effect_step_data 0x203983 0x41 (by decide) (.base 13 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x1)
      (mov_m32_imm32_rex_effect_exact_data 0x203983 0x41 (by decide) (.base 13 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x1)
      ⟨h.pc,wr.valid root⟩ b203983 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i20398e : Site where
  pc := 0x20398e
  step := fun s => s.set 0x203990 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203990
      (xor_r32_r32_effect_step 0x20398e 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x20398e 0xc0 (by decide))
      h.pc b20398e rfl rfl
    have z : Changed r k root 0x203990 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203990 : Site where
  pc := 0x203990
  step := fun s => s.set 0x203997 1 (((memLoad s.ram (s.g 0 + 0x20c000) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x20c000) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x20c000)).addr (stage r k) 0x203997 = s.g 0 + 0x20c000 := by
      change reg (stage r k) 0 + 0x20c000 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203997
      (movzx_r32_m8_effect_step_data 0x203990 1 (.base 0 (.d32 0x20c000)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x203990 1 (.base 0 (.d32 0x20c000)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203990 rfl rfl
    have z : Changed r k root 0x203997 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x20c000)).addr (stage r k) 0x203997) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i203997 : Site where
  pc := 0x203997
  step := fun s => s.write 0x20399b (s.g 12 + (s.g 0 <<< 0) + 0x0) ((s.g 1).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 12 + (s.g 0 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 0) 0 .none).addr (stage r k) 0x20399b = s.g 12 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x20399b ((reg (stage r k) 1).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x203997 0x41 (by decide) 1 (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x203997 0x41 (by decide) 1 (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203997 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i20399b : Site where
  pc := 0x20399b
  step := fun s => s.set 0x20399e 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20399e
      (inc_r64_effect_step 0x20399b 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x20399b 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b20399b rfl rfl
    have z : Changed r k root 0x20399e 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20399e : Site where
  pc := 0x20399e
  step := fun s => (s.go 0x2039a2).signal 4 (condHolds 4 (cmpSpec (s.g 0) (0x9#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039a2
      (cmp_r64_imm8_effect_step 0x20399e 0x48 0xf8 0x9 (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x20399e 0x48 0xf8 0x9 (by decide) (by decide) (by decide))
      h.pc b20399e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 0) (0x9#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2039a2 : Site where
  pc := 0x2039a2
  step := fun s => s.go (if (!s.bit) then 0x203990 else 0x2039a4)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xec (!s.bit) (u.ne g) b2039a2 (by decide))

def i2039a4 : Site where
  pc := 0x2039a4
  step := fun s => s.write 0x2039ac (s.g 13 + 0x222b11) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222b11) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222b11)).addr (stage r k) 0x2039ac = s.g 13 + 0x222b11 := by
      change reg (stage r k) 13 + 0x222b11 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2039ac (0x0#8) wr
      (mov_m8_imm8_rex_effect_step_data 0x2039a4 0x41 (by decide) (.base 13 (.d32 0x222b11)) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_rex_effect_exact_data 0x2039a4 0x41 (by decide) (.base 13 (.d32 0x222b11)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b2039a4 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8RexEffect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i2039ac : Site where
  pc := 0x2039ac
  step := fun s => s.set 0x2039af 0 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039af
      (mov_r64_r64_effect_step 0x2039ac 0x48 0xd8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2039ac 0x48 0xd8 (by decide) (by decide))
      h.pc b2039ac rfl rfl
    have z : Changed r k root 0x2039af 0 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2039af : Site where
  pc := 0x2039af
  step := fun s => (s.go 0x2039b2).signal 4 ((((s.g 15) &&& (s.g 15)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039b2
      (test_r64_r64_effect_step 0x2039af 0x4d 0xff (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2039af 0x4d 0xff (by decide) (by decide))
      h.pc b2039af rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 15) &&& (reg (stage r k) 15)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2039b2 : Site where
  pc := 0x2039b2
  step := fun s => s.go (if s.bit then 0x2039d4 else 0x2039b4)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x20 s.bit (u.cond g (by decide)) b2039b2 (by decide))

def i2039b4 : Site where
  pc := 0x2039b4
  step := fun s => s.set 0x2039b7 3 ((s.g 3) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039b7
      (inc_r64_effect_step 0x2039b4 0x48 0xc3 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x2039b4 0x48 0xc3 (by decide) (by decide) (by decide))
      h.pc b2039b4 rfl rfl
    have z : Changed r k root 0x2039b7 3 ((reg (stage r k) 3) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2039b7 : Site where
  pc := 0x2039b7
  step := fun s => s.set 0x2039be 12 ((s.g 12) + (0x2068#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039be
      (add_r64_imm32_effect_step 0x2039b7 0x49 0xc4 0x2068 (by decide) (by decide) (by decide))
      (add_r64_imm32_effect_exact 0x2039b7 0x49 0xc4 0x2068 (by decide) (by decide) (by decide))
      h.pc b2039b7 rfl rfl
    have z : Changed r k root 0x2039be 12 ((reg (stage r k) 12) + (0x2068#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2039be : Site where
  pc := 0x2039be
  step := fun s => (s.go 0x2039c5).signal 4 (condHolds 4 (cmpSpec (s.g 3) (0x100#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039c5
      (cmp_r64_imm32_effect_step 0x2039be 0x48 0xfb 0x100 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x2039be 0x48 0xfb 0x100 (by decide) (by decide) (by decide))
      h.pc b2039be rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 3) (0x100#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2039c5 : Site where
  pc := 0x2039c5
  step := fun s => s.go (if (!s.bit) then 0x203930 else 0x2039cb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xffffff65 (!s.bit) (u.ne g) b2039c5 (by decide))

def i2039d4 : Site where
  pc := 0x2039d4
  step := fun s => s.set 0x2039d7 6 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039d7
      (mov_r64_r64_effect_step 0x2039d4 0x48 0xc6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2039d4 0x48 0xc6 (by decide) (by decide))
      h.pc b2039d4 rfl rfl
    have z : Changed r k root 0x2039d7 6 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2039d7 : Site where
  pc := 0x2039d7
  step := fun s => (s.go 0x2039da).signal 8 (((s.g 6) &&& (s.g 6)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039da
      (test_r64_r64_effect_step 0x2039d7 0x48 0xf6 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2039d7 0x48 0xf6 (by decide) (by decide))
      h.pc b2039d7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 6) &&& (reg (stage r k) 6)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i2039da : Site where
  pc := 0x2039da
  step := fun s => s.go (if s.bit then 0x203b50 else 0x2039e0)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 8 0x170 s.bit (u.cond g (by decide)) b2039da (by decide))

def i2039e0 : Site where
  pc := 0x2039e0
  step := fun s => s.set 0x2039e7 0 ((0xffffffffffffffe4#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039e7
      (mov_r64_imm32_effect_step 0x2039e0 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffe4)
      (mov_r64_imm32_effect_exact 0x2039e0 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffe4)
      h.pc b2039e0 rfl rfl
    have z : Changed r k root 0x2039e7 0 ((0xffffffffffffffe4#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2039e7 : Site where
  pc := 0x2039e7
  step := fun s => (s.go 0x2039ef).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (0x4292e0) 64) (0xffffffffffffffff#64)))
  guard := fun s _ => Readable s (0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x2258f1).addr (stage r k) 0x2039ef = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2039ef
      (cmp_m64_imm8_effect_step_data 0x2039e7 0x48 (by decide) (.rip 0x2258f1) (by decide) (by decide) (by decide) 0xff)
      (cmp_m64_imm8_effect_exact_data 0x2039e7 0x48 (by decide) (.rip 0x2258f1) (by decide) (by decide) (by decide) 0xff)
      ⟨h.pc,rd.limit,rd⟩ b2039e7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip 0x2258f1).addr (stage r k) 0x2039ef) 64) (0xffffffffffffffff#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2039ef : Site where
  pc := 0x2039ef
  step := fun s => s.go (if s.bit then 0x203acc else 0x2039f5)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xd7 s.bit (u.cond g (by decide)) b2039ef (by decide))

def i2039f5 : Site where
  pc := 0x2039f5
  step := fun s => s.write 0x2039f9 (s.g 5 + 0xffffffffffffffd0) (s.g 6)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x2039f9 = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2039f9 (reg (stage r k) 6) wr
      (mov_m64_r64_effect_step_data 0x2039f5 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x2039f5 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b2039f5 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i2039f9 : Site where
  pc := 0x2039f9
  step := fun s => s.set 0x2039fe 3 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2039fe
      (mov_r32_imm32_effect_step 0x2039f9 0xbb (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x2039f9 0xbb (by unfold MovImmOpcode; decide) 0x1)
      h.pc b2039f9 rfl rfl
    have z : Changed r k root 0x2039fe 3 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2039fe : Site where
  pc := 0x2039fe
  step := fun s => s.set 0x203a04 12 (((0x224b70#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a04
      (mov_r32_imm32_rex_effect_step 0x2039fe 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      (mov_r32_imm32_rex_effect_exact 0x2039fe 0x41 0xbc (by decide) (by unfold MovImmOpcode; decide) 0x224b70)
      h.pc b2039fe rfl rfl
    have z : Changed r k root 0x203a04 12 (((0x224b70#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203a04 : Site where
  pc := 0x203a04
  step := fun s => s.go 0x203a10
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a10
      (nop_m_effect_step 0x203a04 [0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x203a04 [0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b203a04 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i203a10 : Site where
  pc := 0x203a10
  step := fun s => s.set 0x203a17 13 (BitVec.ofInt 64 ((s.g 3).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a17
      (imul_r64_r64_imm32_effect_step 0x203a10 0x4c (by decide) 0xeb (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x203a10 0x4c (by decide) 0xeb (by decide) 0x2068)
      h.pc b203a10 rfl rfl
    have z : Changed r k root 0x203a17 13 (BitVec.ofInt 64 ((reg (stage r k) 3).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a17 : Site where
  pc := 0x203a17
  step := fun s => s.set 0x203a1e 15 ((memLoad s.ram (s.g 13 + 0x222ae0) 64))
  guard := fun s _ => Readable s (s.g 13 + 0x222ae0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222ae0)).addr (stage r k) 0x203a1e = s.g 13 + 0x222ae0 := by
      change reg (stage r k) 13 + 0x222ae0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203a1e
      (mov_r64_m64_effect_step_data 0x203a17 0x4d (by decide) 7 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203a17 0x4d (by decide) 7 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203a17 rfl rfl
    have z : Changed r k root 0x203a1e 15 ((memLoad (stage r k).external ((AddrMode.base 13 (.d32 0x222ae0)).addr (stage r k) 0x203a1e) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203a1e : Site where
  pc := 0x203a1e
  step := fun s => (s.go 0x203a21).signal 4 ((((s.g 15) &&& (s.g 15)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a21
      (test_r64_r64_effect_step 0x203a1e 0x4d 0xff (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203a1e 0x4d 0xff (by decide) (by decide))
      h.pc b203a1e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 15) &&& (reg (stage r k) 15)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203a21 : Site where
  pc := 0x203a21
  step := fun s => s.go (if (!s.bit) then 0x203a9f else 0x203a23)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x7c (!s.bit) (u.ne g) b203a21 (by decide))

def i203a23 : Site where
  pc := 0x203a23
  step := fun s => s.set 0x203a2a 14 ((s.g 13 + 0x222ae0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a2a
      (lea_r64_effect_step 0x203a23 0x4d (by decide) 6 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203a23 0x4d (by decide) 6 (.base 13 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      h.pc b203a23 rfl rfl
    have z : Changed r k root 0x203a2a 14 ((reg (stage r k) 13 + 0x222ae0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a2a : Site where
  pc := 0x203a2a
  step := fun s => s.set 0x203a2f 2 (((0x2068#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a2f
      (mov_r32_imm32_effect_step 0x203a2a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      (mov_r32_imm32_effect_exact 0x203a2a 0xba (by unfold MovImmOpcode; decide) 0x2068)
      h.pc b203a2a rfl rfl
    have z : Changed r k root 0x203a2f 2 (((0x2068#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203a2f : Site where
  pc := 0x203a2f
  step := fun s => s.set 0x203a32 7 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a32
      (mov_r64_r64_effect_step 0x203a2f 0x4c 0xf7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203a2f 0x4c 0xf7 (by decide) (by decide))
      h.pc b203a2f rfl rfl
    have z : Changed r k root 0x203a32 7 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a32 : Site where
  pc := 0x203a32
  step := fun s => s.set 0x203a34 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a34
      (xor_r32_r32_effect_step 0x203a32 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x203a32 0xf6 (by decide))
      h.pc b203a32 rfl rfl
    have z : Changed r k root 0x203a34 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a34 : Site where
  pc := 0x203a34
  step := fun s => s.push 0x206ef0 0x203a39
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x34b7 b203a34 (by decide)) rfl

def i203a39 : Site where
  pc := 0x203a39
  step := fun s => s.set 0x203a40 0 ((memLoad s.ram (0x4292e0) 64))
  guard := fun s _ => Readable s (0x4292e0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x2258a0).addr (stage r k) 0x203a40 = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203a40
      (mov_r64_m64_effect_step_data 0x203a39 0x48 (by decide) 0 (.rip 0x2258a0) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203a39 0x48 (by decide) 0 (.rip 0x2258a0) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203a39 rfl rfl
    have z : Changed r k root 0x203a40 0 ((memLoad (stage r k).external ((AddrMode.rip 0x2258a0).addr (stage r k) 0x203a40) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203a40 : Site where
  pc := 0x203a40
  step := fun s => s.write 0x203a43 (s.g 14 + 0x0) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 14 + 0x0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 .none).addr (stage r k) 0x203a43 = s.g 14 + 0x0 := by
      change reg (stage r k) 14 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203a43 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203a40 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203a40 0x49 (by decide) 0 (.base 14 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203a40 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203a43 : Site where
  pc := 0x203a43
  step := fun s => s.set 0x203a46 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a46
      (inc_r64_effect_step 0x203a43 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x203a43 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b203a43 rfl rfl
    have z : Changed r k root 0x203a46 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a46 : Site where
  pc := 0x203a46
  step := fun s => s.write 0x203a4d (0x4292e0) (s.g 0)
  guard := fun s P => WritableBytes s (0x4292e0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x225893).addr (stage r k) 0x203a4d = 0x4292e0 := by
      change 0x4292e0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203a4d (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203a46 0x48 (by decide) 0 (.rip 0x225893) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203a46 0x48 (by decide) 0 (.rip 0x225893) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203a46 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203a4d : Site where
  pc := 0x203a4d
  step := fun s => s.set 0x203a57 0 ((0x2000041ed#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a57
      (mov_r64_imm64_effect_step 0x203a4d 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x2000041ed)
      (mov_r64_imm64_effect_exact 0x203a4d 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x2000041ed)
      h.pc b203a4d rfl rfl
    have z : Changed r k root 0x203a57 0 ((0x2000041ed#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203a57 : Site where
  pc := 0x203a57
  step := fun s => s.write 0x203a5e (s.g 13 + 0x222af0) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222af0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222af0)).addr (stage r k) 0x203a5e = s.g 13 + 0x222af0 := by
      change reg (stage r k) 13 + 0x222af0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203a5e (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203a57 0x49 (by decide) 0 (.base 13 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203a57 0x49 (by decide) 0 (.base 13 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203a57 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203a5e : Site where
  pc := 0x203a5e
  step := fun s => s.set 0x203a68 0 ((0x100000000#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a68
      (mov_r64_imm64_effect_step 0x203a5e 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x100000000)
      (mov_r64_imm64_effect_exact 0x203a5e 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x100000000)
      h.pc b203a5e rfl rfl
    have z : Changed r k root 0x203a68 0 ((0x100000000#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203a68 : Site where
  pc := 0x203a68
  step := fun s => s.write 0x203a6f (s.g 13 + 0x222af8) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222af8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222af8)).addr (stage r k) 0x203a6f = s.g 13 + 0x222af8 := by
      change reg (stage r k) 13 + 0x222af8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203a6f (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203a68 0x49 (by decide) 0 (.base 13 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203a68 0x49 (by decide) 0 (.base 13 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203a68 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203a6f : Site where
  pc := 0x203a6f
  step := fun s => s.set 0x203a71 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a71
      (xor_r32_r32_effect_step 0x203a6f 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x203a6f 0xc0 (by decide))
      h.pc b203a6f rfl rfl
    have z : Changed r k root 0x203a71 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a71 : Site where
  pc := 0x203a71
  step := fun s => s.go 0x203a80
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a80
      (nop_m_effect_step 0x203a71 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x203a71 [0x66,0x66,0x66,0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b203a71 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i203a80 : Site where
  pc := 0x203a80
  step := fun s => s.set 0x203a87 1 (((memLoad s.ram (s.g 0 + 0x20c02d) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x20c02d) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x20c02d)).addr (stage r k) 0x203a87 = s.g 0 + 0x20c02d := by
      change reg (stage r k) 0 + 0x20c02d = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203a87
      (movzx_r32_m8_effect_step_data 0x203a80 1 (.base 0 (.d32 0x20c02d)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x203a80 1 (.base 0 (.d32 0x20c02d)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203a80 rfl rfl
    have z : Changed r k root 0x203a87 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x20c02d)).addr (stage r k) 0x203a87) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i203a87 : Site where
  pc := 0x203a87
  step := fun s => s.write 0x203a8b (s.g 12 + (s.g 0 <<< 0) + 0x0) ((s.g 1).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 12 + (s.g 0 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 (some 0) 0 .none).addr (stage r k) 0x203a8b = s.g 12 + (s.g 0 <<< 0) + 0x0 := by
      change reg (stage r k) 12 + (reg (stage r k) 0 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203a8b ((reg (stage r k) 1).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x203a87 0x41 (by decide) 1 (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x203a87 0x41 (by decide) 1 (.sib 12 (some 0) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203a87 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203a8b : Site where
  pc := 0x203a8b
  step := fun s => s.set 0x203a8e 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a8e
      (inc_r64_effect_step 0x203a8b 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x203a8b 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b203a8b rfl rfl
    have z : Changed r k root 0x203a8e 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a8e : Site where
  pc := 0x203a8e
  step := fun s => (s.go 0x203a92).signal 4 (condHolds 4 (cmpSpec (s.g 0) (0x4#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a92
      (cmp_r64_imm8_effect_step 0x203a8e 0x48 0xf8 0x4 (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x203a8e 0x48 0xf8 0x4 (by decide) (by decide) (by decide))
      h.pc b203a8e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 0) (0x4#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203a92 : Site where
  pc := 0x203a92
  step := fun s => s.go (if (!s.bit) then 0x203a80 else 0x203a94)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xec (!s.bit) (u.ne g) b203a92 (by decide))

def i203a94 : Site where
  pc := 0x203a94
  step := fun s => s.write 0x203a9c (s.g 13 + 0x222b0c) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 13 + 0x222b0c) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 13 (.d32 0x222b0c)).addr (stage r k) 0x203a9c = s.g 13 + 0x222b0c := by
      change reg (stage r k) 13 + 0x222b0c = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203a9c (0x0#8) wr
      (mov_m8_imm8_rex_effect_step_data 0x203a94 0x41 (by decide) (.base 13 (.d32 0x222b0c)) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_rex_effect_exact_data 0x203a94 0x41 (by decide) (.base 13 (.d32 0x222b0c)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b203a94 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8RexEffect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i203a9c : Site where
  pc := 0x203a9c
  step := fun s => s.set 0x203a9f 0 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203a9f
      (mov_r64_r64_effect_step 0x203a9c 0x48 0xd8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203a9c 0x48 0xd8 (by decide) (by decide))
      h.pc b203a9c rfl rfl
    have z : Changed r k root 0x203a9f 0 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203a9f : Site where
  pc := 0x203a9f
  step := fun s => (s.go 0x203aa2).signal 4 ((((s.g 15) &&& (s.g 15)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203aa2
      (test_r64_r64_effect_step 0x203a9f 0x4d 0xff (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203a9f 0x4d 0xff (by decide) (by decide))
      h.pc b203a9f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 15) &&& (reg (stage r k) 15)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203aa2 : Site where
  pc := 0x203aa2
  step := fun s => s.go (if s.bit then 0x203ac8 else 0x203aa4)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x24 s.bit (u.cond g (by decide)) b203aa2 (by decide))

def i203aa4 : Site where
  pc := 0x203aa4
  step := fun s => s.set 0x203aa7 3 ((s.g 3) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203aa7
      (inc_r64_effect_step 0x203aa4 0x48 0xc3 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x203aa4 0x48 0xc3 (by decide) (by decide) (by decide))
      h.pc b203aa4 rfl rfl
    have z : Changed r k root 0x203aa7 3 ((reg (stage r k) 3) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203aa7 : Site where
  pc := 0x203aa7
  step := fun s => s.set 0x203aae 12 ((s.g 12) + (0x2068#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203aae
      (add_r64_imm32_effect_step 0x203aa7 0x49 0xc4 0x2068 (by decide) (by decide) (by decide))
      (add_r64_imm32_effect_exact 0x203aa7 0x49 0xc4 0x2068 (by decide) (by decide) (by decide))
      h.pc b203aa7 rfl rfl
    have z : Changed r k root 0x203aae 12 ((reg (stage r k) 12) + (0x2068#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203aae : Site where
  pc := 0x203aae
  step := fun s => (s.go 0x203ab5).signal 4 (condHolds 4 (cmpSpec (s.g 3) (0x100#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ab5
      (cmp_r64_imm32_effect_step 0x203aae 0x48 0xfb 0x100 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x203aae 0x48 0xfb 0x100 (by decide) (by decide) (by decide))
      h.pc b203aae rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 3) (0x100#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203ab5 : Site where
  pc := 0x203ab5
  step := fun s => s.go (if (!s.bit) then 0x203a10 else 0x203abb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xffffff55 (!s.bit) (u.ne g) b203ab5 (by decide))

def i203ac8 : Site where
  pc := 0x203ac8
  step := fun s => s.set 0x203acc 6 ((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x203acc = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203acc
      (mov_r64_m64_effect_step_data 0x203ac8 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203ac8 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203ac8 rfl rfl
    have z : Changed r k root 0x203acc 6 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x203acc) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203acc : Site where
  pc := 0x203acc
  step := fun s => (s.go 0x203acf).signal 8 (((s.g 0) &&& (s.g 0)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203acf
      (test_r64_r64_effect_step 0x203acc 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203acc 0x48 0xc0 (by decide) (by decide))
      h.pc b203acc rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 0) &&& (reg (stage r k) 0)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i203acf : Site where
  pc := 0x203acf
  step := fun s => s.go (if s.bit then 0x203b50 else 0x203ad1)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 8 0x7f s.bit (u.cond g (by decide)) b203acf (by decide))

def i203ad1 : Site where
  pc := 0x203ad1
  step := fun s => s.write 0x203ad7 (0x4292f0) ((s.g 0).setWidth 32)
  guard := fun s P => WritableBytes s (0x4292f0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x225819).addr (stage r k) 0x203ad7 = 0x4292f0 := by
      change 0x4292f0 = _
      exact rfl
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203ad7 ((reg (stage r k) 0).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x203ad1 0 (.rip 0x225819) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x203ad1 0 (.rip 0x225819) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203ad1 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203ad7 : Site where
  pc := 0x203ad7
  step := fun s => s.set 0x203adb 1 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x203adb = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203adb
      (mov_r64_m64_effect_step_data 0x203ad7 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203ad7 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203ad7 rfl rfl
    have z : Changed r k root 0x203adb 1 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x203adb) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203adb : Site where
  pc := 0x203adb
  step := fun s => (s.go 0x203ae2).signal 2 (condHolds 2 (cmpSpec (s.g 1) (0x800000#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ae2
      (cmp_r64_imm32_effect_step 0x203adb 0x48 0xf9 0x800000 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x203adb 0x48 0xf9 0x800000 (by decide) (by decide) (by decide))
      h.pc b203adb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (0x800000#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 2 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203ae2 : Site where
  pc := 0x203ae2
  step := fun s => (s.set 0x203ae7 0 (((0x800000#32)).setWidth 64)).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ae7
      (mov_r32_imm32_effect_step 0x203ae2 0xb8 (by unfold MovImmOpcode; decide) 0x800000)
      (mov_r32_imm32_effect_exact 0x203ae2 0xb8 (by unfold MovImmOpcode; decide) 0x800000)
      h.pc b203ae2 rfl rfl
    have z : Changed r k root 0x203ae7 0 (((0x800000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (rfl)) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i203ae7 : Site where
  pc := 0x203ae7
  step := fun s => s.set 0x203aeb 0 (if s.bit then (s.g 1) else (s.g 0))
  guard := fun s _ => s.test = 2
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203aeb
      (cmov_r64_r64_effect_step 0x203ae7 2 0x48 (by decide) 0xc1 (by decide) s.bit)
      (cmov_r64_r64_effect_exact 0x203ae7 2 0x48 (by decide) 0xc1 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b203ae7 rfl rfl
    have z : Changed r k root 0x203aeb 0 (if s.bit then (reg (stage r k) 1) else (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i203aeb : Site where
  pc := 0x203aeb
  step := fun s => (s.go 0x203aee).signal 4 ((((s.g 1) &&& (s.g 1)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203aee
      (test_r64_r64_effect_step 0x203aeb 0x48 0xc9 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203aeb 0x48 0xc9 (by decide) (by decide))
      h.pc b203aeb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 1) &&& (reg (stage r k) 1)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203aee : Site where
  pc := 0x203aee
  step := fun s => s.go (if s.bit then 0x203b41 else 0x203af0)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x51 s.bit (u.cond g (by decide)) b203aee (by decide))

def i203af0 : Site where
  pc := 0x203af0
  step := fun s => s.set 0x203af7 2 ((s.g 0 + 0xfff))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203af7
      (lea_r64_effect_step 0x203af0 0x48 (by decide) 2 (.base 0 (.d32 0xfff)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203af0 0x48 (by decide) 2 (.base 0 (.d32 0xfff)) (by decide) (by decide) (by decide))
      h.pc b203af0 rfl rfl
    have z : Changed r k root 0x203af7 2 ((reg (stage r k) 0 + 0xfff)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203af7 : Site where
  pc := 0x203af7
  step := fun s => s.set 0x203afb 2 ((s.g 2) >>> 12)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203afb
      (shr_r64_imm8_effect_step 0x203af7 0x48 0xea 0xc (by decide) (by decide) (by decide))
      (shr_r64_imm8_effect_exact 0x203af7 0x48 0xea 0xc (by decide) (by decide) (by decide))
      h.pc b203af7 rfl rfl
    have z : Changed r k root 0x203afb 2 ((reg (stage r k) 2) >>> 12) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203afb : Site where
  pc := 0x203afb
  step := fun s => s.set 0x203b02 6 (BitVec.ofInt 64 ((s.g 6).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b02
      (imul_r64_r64_imm32_effect_step 0x203afb 0x48 (by decide) 0xf6 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x203afb 0x48 (by decide) 0xf6 (by decide) 0x2068)
      h.pc b203afb rfl rfl
    have z : Changed r k root 0x203b02 6 (BitVec.ofInt 64 ((reg (stage r k) 6).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203b02 : Site where
  pc := 0x203b02
  step := fun s => s.set 0x203b04 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b04
      (xor_r32_r32_effect_step 0x203b02 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x203b02 0xc9 (by decide))
      h.pc b203b02 rfl rfl
    have z : Changed r k root 0x203b04 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203b04 : Site where
  pc := 0x203b04
  step := fun s => s.go 0x203b10
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b10
      (nop_m_effect_step 0x203b04 [0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      (nop_m_effect_exact 0x203b04 [0x66,0x66,0x66,0x2e] (by simp [NopPrefix] <;> decide) (by decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide) (by decide) (by decide))
      h.pc b203b04 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    exact u.keep z

def i203b10 : Site where
  pc := 0x203b10
  step := fun s => s.set 0x203b15 7 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b15
      (mov_r32_imm32_effect_step 0x203b10 0xbf (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x203b10 0xbf (by unfold MovImmOpcode; decide) 0x1)
      h.pc b203b10 rfl rfl
    have z : Changed r k root 0x203b15 7 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203b15 : Site where
  pc := 0x203b15
  step := fun s => s.set 0x203b18 7 ((s.g 7) <<< (shiftCount 64 ((s.g 1).setWidth 8)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b18
      (shl_r64_cl_effect_step 0x203b15 0x48 0xe7 (by decide) (by decide) (by decide))
      (shl_r64_cl_effect_exact 0x203b15 0x48 0xe7 (by decide) (by decide) (by decide))
      h.pc b203b15 rfl rfl
    have z : Changed r k root 0x203b18 7 ((reg (stage r k) 7) <<< (shiftCount 64 ((reg (stage r k) 1).setWidth 8))) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i203b18 : Site where
  pc := 0x203b18
  step := fun s => s.set 0x203b1b 8 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b1b
      (mov_r64_r64_effect_step 0x203b18 0x49 0xc8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203b18 0x49 0xc8 (by decide) (by decide))
      h.pc b203b18 rfl rfl
    have z : Changed r k root 0x203b1b 8 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203b1b : Site where
  pc := 0x203b1b
  step := fun s => s.set 0x203b1f 8 ((s.g 8) >>> 6)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b1f
      (shr_r64_imm8_effect_step 0x203b1b 0x49 0xe8 0x6 (by decide) (by decide) (by decide))
      (shr_r64_imm8_effect_exact 0x203b1b 0x49 0xe8 0x6 (by decide) (by decide) (by decide))
      h.pc b203b1b rfl rfl
    have z : Changed r k root 0x203b1f 8 ((reg (stage r k) 8) >>> 6) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203b1f : Site where
  pc := 0x203b1f
  step := fun s => s.write 0x203b27 ((s.g 8 <<< 3) + 0x429300) ((memLoad s.ram ((s.g 8 <<< 3) + 0x429300) 64) ||| (s.g 7))
  guard := fun s P => WritableBytes s ((s.g 8 <<< 3) + 0x429300) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.abs (some 8) 3 0x429300).addr (stage r k) 0x203b27 = (s.g 8 <<< 3) + 0x429300 := by
      change (reg (stage r k) 8 <<< 3) + 0x429300 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203b27 (memLoad (stage r k).external ((AddrMode.abs (some 8) 3 0x429300).addr (stage r k) 0x203b27) 64 ||| (reg (stage r k) 7)) wr
      (or_m64_r64_effect_step_data 0x203b1f 0x4a (by decide) 7 (.abs (some 8) 3 0x429300) (by decide) (by decide) (by decide))
      (or_m64_r64_effect_exact_data 0x203b1f 0x4a (by decide) 7 (.abs (some 8) 3 0x429300) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root,wr.toBacked⟩ b203b1f (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp)
    rw [Backed.load (n := 64) wr.toBacked,stage_ram,addr] at st
    exact u.store g o h.covered st (by rw [u.load 64 g.readable,u.regs])

def i203b27 : Site where
  pc := 0x203b27
  step := fun s => s.set 0x203b2b 7 ((s.g 1 + 0x1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b2b
      (lea_r64_effect_step 0x203b27 0x48 (by decide) 7 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203b27 0x48 (by decide) 7 (.base 1 (.d8 0x1)) (by decide) (by decide) (by decide))
      h.pc b203b27 rfl rfl
    have z : Changed r k root 0x203b2b 7 ((reg (stage r k) 1 + 0x1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203b2b : Site where
  pc := 0x203b2b
  step := fun s => s.write 0x203b32 (s.g 6 + (s.g 1 <<< 2) + 0x222b48) ((s.g 7).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 6 + (s.g 1 <<< 2) + 0x222b48) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 6 (some 1) 2 (.d32 0x222b48)).addr (stage r k) 0x203b32 = s.g 6 + (s.g 1 <<< 2) + 0x222b48 := by
      change reg (stage r k) 6 + (reg (stage r k) 1 <<< 2) + 0x222b48 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203b32 ((reg (stage r k) 7).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x203b2b 7 (.sib 6 (some 1) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x203b2b 7 (.sib 6 (some 1) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203b2b (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203b32 : Site where
  pc := 0x203b32
  step := fun s => s.set 0x203b35 1 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b35
      (mov_r64_r64_effect_step 0x203b32 0x48 0xf9 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203b32 0x48 0xf9 (by decide) (by decide))
      h.pc b203b32 rfl rfl
    have z : Changed r k root 0x203b35 1 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203b35 : Site where
  pc := 0x203b35
  step := fun s => (s.go 0x203b38).signal 4 (condHolds 4 (cmpSpec (s.g 2) (s.g 7)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b38
      (cmp_r64_r64_effect_step 0x203b35 0x48 0xfa (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x203b35 0x48 0xfa (by decide) (by decide))
      h.pc b203b35 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 2) (reg (stage r k) 7) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i203b38 : Site where
  pc := 0x203b38
  step := fun s => s.go (if (!s.bit) then 0x203b10 else 0x203b3a)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xd6 (!s.bit) (u.ne g) b203b38 (by decide))

def i203b3a : Site where
  pc := 0x203b3a
  step := fun s => s.write 0x203b41 (s.g 6 + 0x222ae8) (s.g 0)
  guard := fun s P => WritableBytes s (s.g 6 + 0x222ae8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222ae8)).addr (stage r k) 0x203b41 = s.g 6 + 0x222ae8 := by
      change reg (stage r k) 6 + 0x222ae8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203b41 (reg (stage r k) 0) wr
      (mov_m64_r64_effect_step_data 0x203b3a 0x48 (by decide) 0 (.base 6 (.d32 0x222ae8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203b3a 0x48 (by decide) 0 (.base 6 (.d32 0x222ae8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203b3a (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203b41 : Site where
  pc := 0x203b41
  step := fun s => s.set 0x203b45 4 ((s.g 4) + (0x18#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203b45
      (add_r64_imm8_effect_step 0x203b41 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x203b41 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
      h.pc b203b41 rfl rfl
    have z : Changed r k root 0x203b45 4 ((reg (stage r k) 4) + (0x18#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203b45 : Site where
  pc := 0x203b45
  step := fun s => s.pop 0x203b46 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b203b45)

def i203b46 : Site where
  pc := 0x203b46
  step := fun s => s.pop 0x203b48 12
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5c (by unfold PopOpcode; decide) (by decide) b203b46)

def i203b48 : Site where
  pc := 0x203b48
  step := fun s => s.pop 0x203b4a 13
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b203b48)

def i203b4a : Site where
  pc := 0x203b4a
  step := fun s => s.pop 0x203b4c 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b203b4a)

def i203b4c : Site where
  pc := 0x203b4c
  step := fun s => s.pop 0x203b4e 15
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5f (by unfold PopOpcode; decide) (by decide) b203b4c)

def i203b4e : Site where
  pc := 0x203b4e
  step := fun s => s.pop 0x203b4f 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b203b4e)

def i203b4f : Site where
  pc := 0x203b4f
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b203b4f) rfl

def i203c70 : Site where
  pc := 0x203c70
  step := fun s => (s.go 0x203c77).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x203c77 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203c77
      (cmp_m32_imm8_effect_step_data 0x203c70 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x203c70 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b203c70 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x203c77) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203c77 : Site where
  pc := 0x203c77
  step := fun s => s.go (if s.bit then 0x203d4d else 0x203c7d)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xd0 s.bit (u.cond g (by decide)) b203c77 (by decide))

def i203c7d : Site where
  pc := 0x203c7d
  step := fun s => s.push 0x203c7e (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b203c7d) (u.regs _)

def i203c7e : Site where
  pc := 0x203c7e
  step := fun s => s.set 0x203c81 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203c81
      (mov_r64_r64_effect_step 0x203c7e 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203c7e 0x48 0xe5 (by decide) (by decide))
      h.pc b203c7e rfl rfl
    have z : Changed r k root 0x203c81 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203c81 : Site where
  pc := 0x203c81
  step := fun s => s.push 0x203c83 (s.g 15)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x57 (by unfold PushOpcode; decide) b203c81) (u.regs _)

def i203c83 : Site where
  pc := 0x203c83
  step := fun s => s.push 0x203c85 (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b203c83) (u.regs _)

def i203c85 : Site where
  pc := 0x203c85
  step := fun s => s.push 0x203c87 (s.g 13)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b203c85) (u.regs _)

def i203c87 : Site where
  pc := 0x203c87
  step := fun s => s.push 0x203c89 (s.g 12)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x54 (by unfold PushOpcode; decide) b203c87) (u.regs _)

def i203c89 : Site where
  pc := 0x203c89
  step := fun s => s.push 0x203c8a (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b203c89) (u.regs _)

def i203c8a : Site where
  pc := 0x203c8a
  step := fun s => s.set 0x203c8e 4 ((s.g 4) - (0x18#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203c8e
      (sub_r64_imm8_effect_step 0x203c8a 0x48 0xec 0x18 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x203c8a 0x48 0xec 0x18 (by decide) (by decide) (by decide))
      h.pc b203c8a rfl rfl
    have z : Changed r k root 0x203c8e 4 ((reg (stage r k) 4) - (0x18#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203c8e : Site where
  pc := 0x203c8e
  step := fun s => s.set 0x203c91 3 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203c91
      (mov_r64_r64_effect_step 0x203c8e 0x48 0xd3 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203c8e 0x48 0xd3 (by decide) (by decide))
      h.pc b203c8e rfl rfl
    have z : Changed r k root 0x203c91 3 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203c91 : Site where
  pc := 0x203c91
  step := fun s => s.set 0x203c94 14 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203c94
      (mov_r64_r64_effect_step 0x203c91 0x49 0xfe (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203c91 0x49 0xfe (by decide) (by decide))
      h.pc b203c91 rfl rfl
    have z : Changed r k root 0x203c94 14 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203c94 : Site where
  pc := 0x203c94
  step := fun s => s.set 0x203c97 15 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203c97
      (mov_r64_r64_effect_step 0x203c94 0x49 0xcf (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203c94 0x49 0xcf (by decide) (by decide))
      h.pc b203c94 rfl rfl
    have z : Changed r k root 0x203c97 15 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203c97 : Site where
  pc := 0x203c97
  step := fun s => s.set 0x203c9b 1 ((s.g 5 + 0xffffffffffffffd0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203c9b
      (lea_r64_effect_step 0x203c97 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203c97 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      h.pc b203c97 rfl rfl
    have z : Changed r k root 0x203c9b 1 ((reg (stage r k) 5 + 0xffffffffffffffd0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203c9b : Site where
  pc := 0x203c9b
  step := fun s => s.set 0x203c9f 8 ((s.g 5 + 0xffffffffffffffd4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203c9f
      (lea_r64_effect_step 0x203c9b 0x4c (by decide) 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203c9b 0x4c (by decide) 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      h.pc b203c9b rfl rfl
    have z : Changed r k root 0x203c9f 8 ((reg (stage r k) 5 + 0xffffffffffffffd4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203c9f : Site where
  pc := 0x203c9f
  step := fun s => s.set 0x203ca4 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ca4
      (mov_r32_imm32_effect_step 0x203c9f 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x203c9f 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b203c9f rfl rfl
    have z : Changed r k root 0x203ca4 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203ca4 : Site where
  pc := 0x203ca4
  step := fun s => s.set 0x203caa 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203caa
      (mov_r32_imm32_rex_effect_step 0x203ca4 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x203ca4 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b203ca4 rfl rfl
    have z : Changed r k root 0x203caa 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203caa : Site where
  pc := 0x203caa
  step := fun s => s.push 0x203f10 0x203caf
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0x261 b203caa (by decide)) rfl

def i203caf : Site where
  pc := 0x203caf
  step := fun s => (s.go 0x203cb2).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cb2
      (test_r64_r64_effect_step 0x203caf 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203caf 0x48 0xc0 (by decide) (by decide))
      h.pc b203caf rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203cb2 : Site where
  pc := 0x203cb2
  step := fun s => s.go (if (!s.bit) then 0x203efe else 0x203cb8)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0x246 (!s.bit) (u.ne g) b203cb2 (by decide))

def i203cb8 : Site where
  pc := 0x203cb8
  step := fun s => s.set 0x203cbb 12 ((((s.g 3).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cbb
      (mov_r32_r32_rex_effect_step 0x203cb8 0x41 0xdc (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x203cb8 0x41 0xdc (by decide) (by decide))
      h.pc b203cb8 rfl rfl
    have z : Changed r k root 0x203cbb 12 ((((reg (stage r k) 3).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203cbb : Site where
  pc := 0x203cbb
  step := fun s => s.set 0x203cbf 12 ((((s.g 12).setWidth 32) &&& (0x3#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cbf
      (and_r32_imm8_rex_effect_step 0x203cbb 0x41 0xe4 0x3 (by decide) (by decide) (by decide))
      (and_r32_imm8_rex_effect_exact 0x203cbb 0x41 0xe4 0x3 (by decide) (by decide) (by decide))
      h.pc b203cbb rfl rfl
    have z : Changed r k root 0x203cbf 12 ((((reg (stage r k) 12).setWidth 32) &&& (0x3#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203cbf : Site where
  pc := 0x203cbf
  step := fun s => s.set 0x203cc6 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cc6
      (mov_r64_imm32_effect_step 0x203cbf 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x203cbf 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b203cbf rfl rfl
    have z : Changed r k root 0x203cc6 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203cc6 : Site where
  pc := 0x203cc6
  step := fun s => (s.go 0x203cca).signal 4 (condHolds 4 (cmpSpec ((s.g 12).setWidth 32) (0x3#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cca
      (cmp_r32_imm8_rex_effect_step 0x203cc6 0x41 0xfc 0x3 (by decide) (by decide) (by decide))
      (cmp_r32_imm8_rex_effect_exact 0x203cc6 0x41 0xfc 0x3 (by decide) (by decide) (by decide))
      h.pc b203cc6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 12).setWidth 32) (0x3#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203cca : Site where
  pc := 0x203cca
  step := fun s => s.go (if s.bit then 0x203efe else 0x203cd0)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x22e s.bit (u.cond g (by decide)) b203cca (by decide))

def i203cd0 : Site where
  pc := 0x203cd0
  step := fun s => s.set 0x203cd3 7 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cd3
      (mov_r64_r64_effect_step 0x203cd0 0x4c 0xf7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203cd0 0x4c 0xf7 (by decide) (by decide))
      h.pc b203cd0 rfl rfl
    have z : Changed r k root 0x203cd3 7 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203cd3 : Site where
  pc := 0x203cd3
  step := fun s => s.set 0x203cd5 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cd5
      (xor_r32_r32_effect_step 0x203cd3 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x203cd3 0xf6 (by decide))
      h.pc b203cd3 rfl rfl
    have z : Changed r k root 0x203cd5 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203cd5 : Site where
  pc := 0x203cd5
  step := fun s => s.push 0x202120 0x203cda
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xffffe446 b203cd5 (by decide)) rfl

def i203cda : Site where
  pc := 0x203cda
  step := fun s => (s.go 0x203cdd).signal 8 (((s.g 0) &&& (s.g 0)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cdd
      (test_r64_r64_effect_step 0x203cda 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203cda 0x48 0xc0 (by decide) (by decide))
      h.pc b203cda rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 0) &&& (reg (stage r k) 0)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i203cdd : Site where
  pc := 0x203cdd
  step := fun s => s.go (if s.bit then 0x203efe else 0x203ce3)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 8 0x21b s.bit (u.cond g (by decide)) b203cdd (by decide))

def i203ce3 : Site where
  pc := 0x203ce3
  step := fun s => s.set 0x203ce6 2 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ce6
      (mov_r64_r64_effect_step 0x203ce3 0x48 0xc2 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203ce3 0x48 0xc2 (by decide) (by decide))
      h.pc b203ce3 rfl rfl
    have z : Changed r k root 0x203ce6 2 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ce6 : Site where
  pc := 0x203ce6
  step := fun s => s.set 0x203ce9 1 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x203ce9 = s.g 5 + 0xffffffffffffffd4 := by
      change reg (stage r k) 5 + 0xffffffffffffffd4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203ce9
      (mov_r32_m32_low_effect_step_data 0x203ce6 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x203ce6 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203ce6 rfl rfl
    have z : Changed r k root 0x203ce9 1 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x203ce9) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203ce9 : Site where
  pc := 0x203ce9
  step := fun s => s.set 0x203cee 0 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cee
      (mov_r32_imm32_effect_step 0x203ce9 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x203ce9 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b203ce9 rfl rfl
    have z : Changed r k root 0x203cee 0 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203cee : Site where
  pc := 0x203cee
  step := fun s => (s.go 0x203cf1).signal 4 (condHolds 4 (cmpSpec (s.g 1) (s.g 0)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cf1
      (cmp_r64_r64_effect_step 0x203cee 0x48 0xc1 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x203cee 0x48 0xc1 (by decide) (by decide))
      h.pc b203cee rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (reg (stage r k) 0) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i203cf1 : Site where
  pc := 0x203cf1
  step := fun s => s.go (if s.bit then 0x203d55 else 0x203cf3)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x62 s.bit (u.cond g (by decide)) b203cf1 (by decide))

def i203cf3 : Site where
  pc := 0x203cf3
  step := fun s => s.set 0x203cf5 6 ((((s.g 3).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cf5
      (mov_r32_r32_effect_step 0x203cf3 0xde (by decide))
      (mov_r32_r32_effect_exact 0x203cf3 0xde (by decide))
      h.pc b203cf3 rfl rfl
    have z : Changed r k root 0x203cf5 6 ((((reg (stage r k) 3).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203cf5 : Site where
  pc := 0x203cf5
  step := fun s => s.set 0x203cf7 6 ((~~~((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cf7
      (not_r32_effect_step 0x203cf5 0xd6 (by decide) (by decide))
      (not_r32_effect_exact 0x203cf5 0xd6 (by decide) (by decide))
      h.pc b203cf5 rfl rfl
    have z : Changed r k root 0x203cf7 6 ((~~~((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203cf7 : Site where
  pc := 0x203cf7
  step := fun s => s.set 0x203cfe 0 ((0xffffffffffffffef#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203cfe
      (mov_r64_imm32_effect_step 0x203cf7 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffef)
      (mov_r64_imm32_effect_exact 0x203cf7 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffef)
      h.pc b203cf7 rfl rfl
    have z : Changed r k root 0x203cfe 0 ((0xffffffffffffffef#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203cfe : Site where
  pc := 0x203cfe
  step := fun s => (s.go 0x203d02).signal 4 (((((s.g 6).setWidth 8) &&& (0xc0#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d02
      (test_r8_imm8_effect_step 0x203cfe 0x40 0xc6 0xc0 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x203cfe 0x40 0xc6 0xc0 (by decide) (by decide) (by decide))
      h.pc b203cfe rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 6).setWidth 8) &&& (0xc0#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203d02 : Site where
  pc := 0x203d02
  step := fun s => s.go (if s.bit then 0x203efe else 0x203d08)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x1f6 s.bit (u.cond g (by decide)) b203d02 (by decide))

def i203d08 : Site where
  pc := 0x203d08
  step := fun s => s.set 0x203d0f 1 (BitVec.ofInt 64 ((s.g 1).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d0f
      (imul_r64_r64_imm32_effect_step 0x203d08 0x48 (by decide) 0xc9 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x203d08 0x48 (by decide) 0xc9 (by decide) 0x2068)
      h.pc b203d08 rfl rfl
    have z : Changed r k root 0x203d0f 1 (BitVec.ofInt 64 ((reg (stage r k) 1).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203d0f : Site where
  pc := 0x203d0f
  step := fun s => s.set 0x203d14 0 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d14
      (mov_r32_imm32_effect_step 0x203d0f 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x203d0f 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b203d0f rfl rfl
    have z : Changed r k root 0x203d14 0 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203d14 : Site where
  pc := 0x203d14
  step := fun s => s.set 0x203d1a 0 ((((s.g 0).setWidth 32) &&& (memLoad s.ram (s.g 1 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x203d1a = s.g 1 + 0x222af0 := by
      change reg (stage r k) 1 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203d1a
      (and_r32_m32_effect_step_data 0x203d14 0 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x203d14 0 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203d14 rfl rfl
    have z : Changed r k root 0x203d1a 0 ((((reg (stage r k) 0).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x203d1a) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i203d1a : Site where
  pc := 0x203d1a
  step := fun s => (s.go 0x203d1f).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d1f
      (cmp_eax_imm32_effect_step 0x203d1a 0x4000)
      (cmp_eax_imm32_effect_exact 0x203d1a 0x4000)
      h.pc b203d1a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203d1f : Site where
  pc := 0x203d1f
  step := fun s => s.go (if (!s.bit) then 0x203de1 else 0x203d25)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xbc (!s.bit) (u.ne g) b203d1f (by decide))

def i203d25 : Site where
  pc := 0x203d25
  step := fun s => s.set 0x203d27 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d27
      (xor_r32_r32_effect_step 0x203d25 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x203d25 0xf6 (by decide))
      h.pc b203d25 rfl rfl
    have z : Changed r k root 0x203d27 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203d27 : Site where
  pc := 0x203d27
  step := fun s => s.set 0x203d2e 0 ((0xffffffffffffffeb#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d2e
      (mov_r64_imm32_effect_step 0x203d27 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffeb)
      (mov_r64_imm32_effect_exact 0x203d27 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffeb)
      h.pc b203d27 rfl rfl
    have z : Changed r k root 0x203d2e 0 ((0xffffffffffffffeb#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203d2e : Site where
  pc := 0x203d2e
  step := fun s => (s.go 0x203d34).signal 4 (((((s.g 3).setWidth 32) &&& (0x200#32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d34
      (test_r32_imm32_effect_step 0x203d2e 0xc3 0x200 (by decide) (by decide))
      (test_r32_imm32_effect_exact 0x203d2e 0xc3 0x200 (by decide) (by decide))
      h.pc b203d2e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 3).setWidth 32) &&& (0x200#32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203d34 : Site where
  pc := 0x203d34
  step := fun s => s.go (if (!s.bit) then 0x203e30 else 0x203d3a)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xf6 (!s.bit) (u.ne g) b203d34 (by decide))

def i203d3a : Site where
  pc := 0x203d3a
  step := fun s => s.set 0x203d3f 7 (((0x4#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d3f
      (mov_r32_imm32_effect_step 0x203d3a 0xbf (by unfold MovImmOpcode; decide) 0x4)
      (mov_r32_imm32_effect_exact 0x203d3a 0xbf (by unfold MovImmOpcode; decide) 0x4)
      h.pc b203d3a rfl rfl
    have z : Changed r k root 0x203d3f 7 (((0x4#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203d3f : Site where
  pc := 0x203d3f
  step := fun s => (s.go 0x203d42).signal 4 (((((s.g 12).setWidth 32) &&& ((s.g 12).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d42
      (test_r32_r32_rex_effect_step 0x203d3f 0x45 0xe4 (by decide) (by decide))
      (test_r32_r32_rex_effect_exact 0x203d3f 0x45 0xe4 (by decide) (by decide))
      h.pc b203d3f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 12).setWidth 32) &&& ((reg (stage r k) 12).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203d42 : Site where
  pc := 0x203d42
  step := fun s => s.go (if s.bit then 0x203e06 else 0x203d48)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xbe s.bit (u.cond g (by decide)) b203d42 (by decide))

def i203d48 : Site where
  pc := 0x203d48
  step := fun s => s.go 0x203e30
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xe3 b203d48 (by decide))

def i203d55 : Site where
  pc := 0x203d55
  step := fun s => s.set 0x203d5c 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d5c
      (mov_r64_imm32_effect_step 0x203d55 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x203d55 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b203d55 rfl rfl
    have z : Changed r k root 0x203d5c 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203d5c : Site where
  pc := 0x203d5c
  step := fun s => (s.go 0x203d5f).signal 4 (((((s.g 3).setWidth 8) &&& (0x40#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d5f
      (test_r8_imm8_low_effect_step 0x203d5c 0xc3 0x40 (by decide) (by decide) (by decide))
      (test_r8_imm8_low_effect_exact 0x203d5c 0xc3 0x40 (by decide) (by decide) (by decide))
      h.pc b203d5c rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 3).setWidth 8) &&& (0x40#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203d5f : Site where
  pc := 0x203d5f
  step := fun s => s.go (if s.bit then 0x203efe else 0x203d65)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x199 s.bit (u.cond g (by decide)) b203d5f (by decide))

def i203d65 : Site where
  pc := 0x203d65
  step := fun s => s.set 0x203d68 7 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x203d68 = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203d68
      (mov_r32_m32_low_effect_step_data 0x203d65 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x203d65 7 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203d65 rfl rfl
    have z : Changed r k root 0x203d68 7 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x203d68) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203d68 : Site where
  pc := 0x203d68
  step := fun s => s.set 0x203d6f 6 (BitVec.ofInt 64 ((s.g 7).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d6f
      (imul_r64_r64_imm32_effect_step 0x203d68 0x48 (by decide) 0xf7 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x203d68 0x48 (by decide) 0xf7 (by decide) 0x2068)
      h.pc b203d68 rfl rfl
    have z : Changed r k root 0x203d6f 6 (BitVec.ofInt 64 ((reg (stage r k) 7).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203d6f : Site where
  pc := 0x203d6f
  step := fun s => (s.go 0x203d76).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 6 + 0x222afc) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 6 + 0x222afc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222afc)).addr (stage r k) 0x203d76 = s.g 6 + 0x222afc := by
      change reg (stage r k) 6 + 0x222afc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203d76
      (cmp_m32_imm8_effect_step_data 0x203d6f (.base 6 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x203d6f (.base 6 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b203d6f rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222afc)).addr (stage r k) 0x203d76) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203d76 : Site where
  pc := 0x203d76
  step := fun s => s.go (if s.bit then 0x203efe else 0x203d7c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x182 s.bit (u.cond g (by decide)) b203d76 (by decide))

def i203d7c : Site where
  pc := 0x203d7c
  step := fun s => s.set 0x203d83 1 (((memLoad s.ram (s.g 14 + 0x2bc) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 14 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 (.d32 0x2bc)).addr (stage r k) 0x203d83 = s.g 14 + 0x2bc := by
      change reg (stage r k) 14 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203d83
      (mov_r32_m32_effect_step_data 0x203d7c 0x41 (by decide) 1 (.base 14 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (mov_r32_m32_effect_exact_data 0x203d7c 0x41 (by decide) 1 (.base 14 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203d7c rfl rfl
    have z : Changed r k root 0x203d83 1 (((memLoad (stage r k).external ((AddrMode.base 14 (.d32 0x2bc)).addr (stage r k) 0x203d83) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203d83 : Site where
  pc := 0x203d83
  step := fun s => s.set 0x203d89 0 (((memLoad s.ram (s.g 6 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 6 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222af0)).addr (stage r k) 0x203d89 = s.g 6 + 0x222af0 := by
      change reg (stage r k) 6 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203d89
      (mov_r32_m32_low_effect_step_data 0x203d83 0 (.base 6 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x203d83 0 (.base 6 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203d83 rfl rfl
    have z : Changed r k root 0x203d89 0 (((memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222af0)).addr (stage r k) 0x203d89) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203d89 : Site where
  pc := 0x203d89
  step := fun s => s.set 0x203d8c 8 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d8c
      (mov_r32_r32_rex_effect_step 0x203d89 0x41 0xc0 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x203d89 0x41 0xc0 (by decide) (by decide))
      h.pc b203d89 rfl rfl
    have z : Changed r k root 0x203d8c 8 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203d8c : Site where
  pc := 0x203d8c
  step := fun s => s.set 0x203d90 8 ((((s.g 8).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d90
      (shr_r32_imm8_rex_effect_step 0x203d8c 0x41 0xe8 0x6 (by decide) (by decide) (by decide))
      (shr_r32_imm8_rex_effect_exact 0x203d8c 0x41 0xe8 0x6 (by decide) (by decide) (by decide))
      h.pc b203d8c rfl rfl
    have z : Changed r k root 0x203d90 8 ((((reg (stage r k) 8).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203d90 : Site where
  pc := 0x203d90
  step := fun s => (s.go 0x203d96).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 6 + 0x222af4) 32) ((s.g 1).setWidth 32)))
  guard := fun s _ => Readable s (s.g 6 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222af4)).addr (stage r k) 0x203d96 = s.g 6 + 0x222af4 := by
      change reg (stage r k) 6 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203d96
      (cmp_m32_r32_effect_step_data 0x203d90 1 (.base 6 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (cmp_m32_r32_effect_exact_data 0x203d90 1 (.base 6 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203d90 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222af4)).addr (stage r k) 0x203d96) 32) ((reg (stage r k) 1).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i203d96 : Site where
  pc := 0x203d96
  step := fun s => s.set 0x203d9a 8 ((if (!s.bit) then ((s.g 0).setWidth 32) else ((s.g 8).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d9a
      (cmov_r32_r32_rex_effect_step 0x203d96 5 0x44 (by decide) 0xc0 (by decide) (!s.bit))
      (cmov_r32_r32_rex_effect_exact 0x203d96 5 0x44 (by decide) 0xc0 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b203d96 rfl rfl
    have z : Changed r k root 0x203d9a 8 ((if (!s.bit) then ((reg (stage r k) 0).setWidth 32) else ((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i203d9a : Site where
  pc := 0x203d9a
  step := fun s => s.set 0x203d9d 8 ((~~~((s.g 8).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203d9d
      (not_r32_rex_effect_step 0x203d9a 0x41 0xd0 (by decide) (by decide) (by decide))
      (not_r32_rex_effect_exact 0x203d9a 0x41 0xd0 (by decide) (by decide) (by decide))
      h.pc b203d9a rfl rfl
    have z : Changed r k root 0x203d9d 8 ((~~~((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203d9d : Site where
  pc := 0x203d9d
  step := fun s => s.set 0x203da4 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203da4
      (mov_r64_imm32_effect_step 0x203d9d 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x203d9d 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b203d9d rfl rfl
    have z : Changed r k root 0x203da4 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203da4 : Site where
  pc := 0x203da4
  step := fun s => (s.go 0x203da8).signal 4 (((((s.g 8).setWidth 8) &&& (0x3#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203da8
      (test_r8_imm8_effect_step 0x203da4 0x41 0xc0 0x3 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x203da4 0x41 0xc0 0x3 (by decide) (by decide) (by decide))
      h.pc b203da4 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 8).setWidth 8) &&& (0x3#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203da8 : Site where
  pc := 0x203da8
  step := fun s => s.go (if (!s.bit) then 0x203efe else 0x203dae)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0x150 (!s.bit) (u.ne g) b203da8 (by decide))

def i203dae : Site where
  pc := 0x203dae
  step := fun s => s.set 0x203db1 12 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203db1
      (mov_r64_r64_effect_step 0x203dae 0x49 0xd4 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203dae 0x49 0xd4 (by decide) (by decide))
      h.pc b203dae rfl rfl
    have z : Changed r k root 0x203db1 12 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203db1 : Site where
  pc := 0x203db1
  step := fun s => s.set 0x203db4 2 ((s.g 15))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203db4
      (mov_r64_r64_effect_step 0x203db1 0x4c 0xfa (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203db1 0x4c 0xfa (by decide) (by decide))
      h.pc b203db1 rfl rfl
    have z : Changed r k root 0x203db4 2 ((reg (stage r k) 15)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203db4 : Site where
  pc := 0x203db4
  step := fun s => s.set 0x203dba 2 ((((s.g 2).setWidth 32) &&& (0x1ff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203dba
      (and_r32_imm32_effect_step 0x203db4 0xe2 0x1ff (by decide) (by decide))
      (and_r32_imm32_effect_exact 0x203db4 0xe2 0x1ff (by decide) (by decide))
      h.pc b203db4 rfl rfl
    have z : Changed r k root 0x203dba 2 ((((reg (stage r k) 2).setWidth 32) &&& (0x1ff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203dba : Site where
  pc := 0x203dba
  step := fun s => s.set 0x203dc0 2 ((((s.g 2).setWidth 32) ||| (0x8000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203dc0
      (or_r32_imm32_effect_step 0x203dba 0xca 0x8000 (by decide) (by decide))
      (or_r32_imm32_effect_exact 0x203dba 0xca 0x8000 (by decide) (by decide))
      h.pc b203dba rfl rfl
    have z : Changed r k root 0x203dc0 2 ((((reg (stage r k) 2).setWidth 32) ||| (0x8000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203dc0 : Site where
  pc := 0x203dc0
  step := fun s => s.set 0x203dc5 6 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203dc5
      (mov_r32_imm32_effect_step 0x203dc0 0xbe (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_effect_exact 0x203dc0 0xbe (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b203dc0 rfl rfl
    have z : Changed r k root 0x203dc5 6 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203dc5 : Site where
  pc := 0x203dc5
  step := fun s => s.push 0x203b60 0x203dca
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffffd96 b203dc5 (by decide)) rfl

def i203dca : Site where
  pc := 0x203dca
  step := fun s => (s.go 0x203dcd).signal 8 (((s.g 0) &&& (s.g 0)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203dcd
      (test_r64_r64_effect_step 0x203dca 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203dca 0x48 0xc0 (by decide) (by decide))
      h.pc b203dca rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 0) &&& (reg (stage r k) 0)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i203dcd : Site where
  pc := 0x203dcd
  step := fun s => s.go (if s.bit then 0x203eef else 0x203dd3)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 8 0x11c s.bit (u.cond g (by decide)) b203dcd (by decide))

def i203dd3 : Site where
  pc := 0x203dd3
  step := fun s => s.write 0x203dd6 (s.g 5 + 0xffffffffffffffd4) ((s.g 0).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffd4) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x203dd6 = s.g 5 + 0xffffffffffffffd4 := by
      change reg (stage r k) 5 + 0xffffffffffffffd4 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203dd6 ((reg (stage r k) 0).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x203dd3 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x203dd3 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203dd3 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203dd6 : Site where
  pc := 0x203dd6
  step := fun s => s.set 0x203ddc 13 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ddc
      (mov_r32_imm32_rex_effect_step 0x203dd6 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_rex_effect_exact 0x203dd6 0x41 0xbd (by decide) (by unfold MovImmOpcode; decide) 0x1)
      h.pc b203dd6 rfl rfl
    have z : Changed r k root 0x203ddc 13 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203ddc : Site where
  pc := 0x203ddc
  step := fun s => s.go 0x203ef2
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0x111 b203ddc (by decide))

def i203de1 : Site where
  pc := 0x203de1
  step := fun s => s.set 0x203de3 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203de3
      (xor_r32_r32_effect_step 0x203de1 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x203de1 0xc0 (by decide))
      h.pc b203de1 rfl rfl
    have z : Changed r k root 0x203de3 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203de3 : Site where
  pc := 0x203de3
  step := fun s => (s.go 0x203de7).signal 4 (condHolds 4 (cmpSpec ((s.g 12).setWidth 32) (0x1#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203de7
      (cmp_r32_imm8_rex_effect_step 0x203de3 0x41 0xfc 0x1 (by decide) (by decide) (by decide))
      (cmp_r32_imm8_rex_effect_exact 0x203de3 0x41 0xfc 0x1 (by decide) (by decide) (by decide))
      h.pc b203de3 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 12).setWidth 32) (0x1#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203de7 : Site where
  pc := 0x203de7
  step := fun s => s.set 0x203dea 0 (mergeGPR 8 (if (!s.bit) then 1#8 else 0#8) (s.g 0))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203dea
      (setcc_r8_effect_step 0x203de7 5 0xc0 (by decide) (by decide) (!s.bit))
      (setcc_r8_effect_exact 0x203de7 5 0xc0 (by decide) (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b203de7 rfl rfl
    have z : Changed r k root 0x203dea 0 (mergeGPR 8 (if (!s.bit) then 1#8 else 0#8) (reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203dea : Site where
  pc := 0x203dea
  step := fun s => (s.go 0x203ded).signal 4 (((((s.g 12).setWidth 32) &&& ((s.g 12).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ded
      (test_r32_r32_rex_effect_step 0x203dea 0x45 0xe4 (by decide) (by decide))
      (test_r32_r32_rex_effect_exact 0x203dea 0x45 0xe4 (by decide) (by decide))
      h.pc b203dea rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 12).setWidth 32) &&& ((reg (stage r k) 12).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203ded : Site where
  pc := 0x203ded
  step := fun s => (s.set 0x203df4 0 ((((s.g 0 <<< 2) + 0x2).setWidth 32).setWidth 64)).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203df4
      (lea_r32_effect_step 0x203ded 0 (.abs (some 0) 2 0x2) (by decide) (by decide) (by decide))
      (lea_r32_effect_exact 0x203ded 0 (.abs (some 0) 2 0x2) (by decide) (by decide) (by decide))
      h.pc b203ded rfl rfl
    have z : Changed r k root 0x203df4 0 ((((reg (stage r k) 0 <<< 2) + 0x2).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i203df4 : Site where
  pc := 0x203df4
  step := fun s => (s.set 0x203df9 6 (((0x4#32)).setWidth 64)).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203df9
      (mov_r32_imm32_effect_step 0x203df4 0xbe (by unfold MovImmOpcode; decide) 0x4)
      (mov_r32_imm32_effect_exact 0x203df4 0xbe (by unfold MovImmOpcode; decide) 0x4)
      h.pc b203df4 rfl rfl
    have z : Changed r k root 0x203df9 6 (((0x4#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (rfl)) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i203df9 : Site where
  pc := 0x203df9
  step := fun s => s.set 0x203dfc 6 ((if (!s.bit) then ((s.g 0).setWidth 32) else ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203dfc
      (cmov_r32_r32_effect_step 0x203df9 5 0xf0 (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x203df9 5 0xf0 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b203df9 rfl rfl
    have z : Changed r k root 0x203dfc 6 ((if (!s.bit) then ((reg (stage r k) 0).setWidth 32) else ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i203dfc : Site where
  pc := 0x203dfc
  step := fun s => s.set 0x203dfe 7 ((((s.g 3).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203dfe
      (mov_r32_r32_effect_step 0x203dfc 0xdf (by decide))
      (mov_r32_r32_effect_exact 0x203dfc 0xdf (by decide))
      h.pc b203dfc rfl rfl
    have z : Changed r k root 0x203dfe 7 ((((reg (stage r k) 3).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203dfe : Site where
  pc := 0x203dfe
  step := fun s => s.set 0x203e01 7 ((((s.g 7).setWidth 32) >>> 8).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e01
      (shr_r32_imm8_effect_step 0x203dfe 0xef 0x8 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x203dfe 0xef 0x8 (by decide) (by decide))
      h.pc b203dfe rfl rfl
    have z : Changed r k root 0x203e01 7 ((((reg (stage r k) 7).setWidth 32) >>> 8).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e01 : Site where
  pc := 0x203e01
  step := fun s => s.set 0x203e04 7 ((((s.g 7).setWidth 32) &&& (0x2#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e04
      (and_r32_imm8_effect_step 0x203e01 0xe7 0x2 (by decide) (by decide))
      (and_r32_imm8_effect_exact 0x203e01 0xe7 0x2 (by decide) (by decide))
      h.pc b203e01 rfl rfl
    have z : Changed r k root 0x203e04 7 ((((reg (stage r k) 7).setWidth 32) &&& (0x2#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e04 : Site where
  pc := 0x203e04
  step := fun s => s.set 0x203e06 7 ((((s.g 7).setWidth 32) ||| ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e06
      (or_r32_r32_effect_step 0x203e04 0xf7 (by decide))
      (or_r32_r32_effect_exact 0x203e04 0xf7 (by decide))
      h.pc b203e04 rfl rfl
    have z : Changed r k root 0x203e06 7 ((((reg (stage r k) 7).setWidth 32) ||| ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i203e06 : Site where
  pc := 0x203e06
  step := fun s => s.set 0x203e0c 0 (((memLoad s.ram (s.g 1 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af4)).addr (stage r k) 0x203e0c = s.g 1 + 0x222af4 := by
      change reg (stage r k) 1 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203e0c
      (mov_r32_m32_low_effect_step_data 0x203e06 0 (.base 1 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x203e06 0 (.base 1 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203e06 rfl rfl
    have z : Changed r k root 0x203e0c 0 (((memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af4)).addr (stage r k) 0x203e0c) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203e0c : Site where
  pc := 0x203e0c
  step := fun s => s.set 0x203e12 1 (((memLoad s.ram (s.g 1 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x203e12 = s.g 1 + 0x222af0 := by
      change reg (stage r k) 1 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203e12
      (mov_r32_m32_low_effect_step_data 0x203e0c 1 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x203e0c 1 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203e0c rfl rfl
    have z : Changed r k root 0x203e12 1 (((memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x203e12) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203e12 : Site where
  pc := 0x203e12
  step := fun s => s.set 0x203e14 6 ((((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e14
      (mov_r32_r32_effect_step 0x203e12 0xce (by decide))
      (mov_r32_r32_effect_exact 0x203e12 0xce (by decide))
      h.pc b203e12 rfl rfl
    have z : Changed r k root 0x203e14 6 ((((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e14 : Site where
  pc := 0x203e14
  step := fun s => s.set 0x203e17 6 ((((s.g 6).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e17
      (shr_r32_imm8_effect_step 0x203e14 0xee 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x203e14 0xee 0x6 (by decide) (by decide))
      h.pc b203e14 rfl rfl
    have z : Changed r k root 0x203e17 6 ((((reg (stage r k) 6).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e17 : Site where
  pc := 0x203e17
  step := fun s => (s.go 0x203e1e).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (memLoad s.ram (s.g 14 + 0x2bc) 32)))
  guard := fun s _ => Readable s (s.g 14 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 14 (.d32 0x2bc)).addr (stage r k) 0x203e1e = s.g 14 + 0x2bc := by
      change reg (stage r k) 14 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203e1e
      (cmp_r32_m32_rex_effect_step_data 0x203e17 0x41 (by decide) 0 (.base 14 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (cmp_r32_m32_rex_effect_exact_data 0x203e17 0x41 (by decide) 0 (.base 14 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203e17 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (memLoad (stage r k).external ((AddrMode.base 14 (.d32 0x2bc)).addr (stage r k) 0x203e1e) 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i203e1e : Site where
  pc := 0x203e1e
  step := fun s => s.set 0x203e21 6 ((if (!s.bit) then ((s.g 1).setWidth 32) else ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e21
      (cmov_r32_r32_effect_step 0x203e1e 5 0xf1 (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x203e1e 5 0xf1 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b203e1e rfl rfl
    have z : Changed r k root 0x203e21 6 ((if (!s.bit) then ((reg (stage r k) 1).setWidth 32) else ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i203e21 : Site where
  pc := 0x203e21
  step := fun s => s.set 0x203e23 6 ((~~~((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e23
      (not_r32_effect_step 0x203e21 0xd6 (by decide) (by decide))
      (not_r32_effect_exact 0x203e21 0xd6 (by decide) (by decide))
      h.pc b203e21 rfl rfl
    have z : Changed r k root 0x203e23 6 ((~~~((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e23 : Site where
  pc := 0x203e23
  step := fun s => (s.go 0x203e25).signal 4 (((((s.g 7).setWidth 32) &&& ((s.g 6).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e25
      (test_r32_r32_effect_step 0x203e23 0xf7 (by decide))
      (test_r32_r32_effect_exact 0x203e23 0xf7 (by decide))
      h.pc b203e23 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 7).setWidth 32) &&& ((reg (stage r k) 6).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i203e25 : Site where
  pc := 0x203e25
  step := fun s => s.set 0x203e29 6 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 6))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e29
      (setcc_r8_rex_effect_step 0x203e25 4 0x40 (by decide) 0xc6 (by decide) s.bit)
      (setcc_r8_rex_effect_exact 0x203e25 4 0x40 (by decide) 0xc6 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b203e25 rfl rfl
    have z : Changed r k root 0x203e29 6 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 6)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e29 : Site where
  pc := 0x203e29
  step := fun s => s.set 0x203e30 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e30
      (mov_r64_imm32_effect_step 0x203e29 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x203e29 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b203e29 rfl rfl
    have z : Changed r k root 0x203e30 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203e30 : Site where
  pc := 0x203e30
  step := fun s => s.set 0x203e33 13 ((((s.g 13).setWidth 32) ^^^ ((s.g 13).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e33
      (xor_r32_r32_rex_effect_step 0x203e30 0x45 0xed (by decide) (by decide))
      (xor_r32_r32_rex_effect_exact 0x203e30 0x45 0xed (by decide) (by decide))
      h.pc b203e30 rfl rfl
    have z : Changed r k root 0x203e33 13 ((((reg (stage r k) 13).setWidth 32) ^^^ ((reg (stage r k) 13).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e33 : Site where
  pc := 0x203e33
  step := fun s => (s.go 0x203e36).signal 4 (((((s.g 6).setWidth 8) &&& ((s.g 6).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e36
      (test_r8_r8_rex_effect_step 0x203e33 0x40 0xf6 (by decide) (by decide))
      (test_r8_r8_rex_effect_exact 0x203e33 0x40 0xf6 (by decide) (by decide))
      h.pc b203e33 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 6).setWidth 8) &&& ((reg (stage r k) 6).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203e36 : Site where
  pc := 0x203e36
  step := fun s => s.go (if s.bit then 0x203efe else 0x203e3c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xc2 s.bit (u.cond g (by decide)) b203e36 (by decide))

def i203e3c : Site where
  pc := 0x203e3c
  step := fun s => s.write 0x203e40 (s.g 5 + 0xffffffffffffffc8) (s.g 2)
  guard := fun s P => WritableBytes s (s.g 5 + 0xffffffffffffffc8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x203e40 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203e40 (reg (stage r k) 2) wr
      (mov_m64_r64_effect_step_data 0x203e3c 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_m64_r64_effect_exact_data 0x203e3c 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203e3c (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64R64Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203e40 : Site where
  pc := 0x203e40
  step := fun s => s.set 0x203e44 15 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x203e44 = s.g 5 + 0xffffffffffffffd4 := by
      change reg (stage r k) 5 + 0xffffffffffffffd4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203e44
      (mov_r32_m32_effect_step_data 0x203e40 0x44 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_effect_exact_data 0x203e40 0x44 (by decide) 7 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203e40 rfl rfl
    have z : Changed r k root 0x203e44 15 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x203e44) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i203e44 : Site where
  pc := 0x203e44
  step := fun s => s.set 0x203e4b 12 (BitVec.ofInt 64 ((s.g 15).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e4b
      (imul_r64_r64_imm32_effect_step 0x203e44 0x4d (by decide) 0xe7 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x203e44 0x4d (by decide) 0xe7 (by decide) 0x2068)
      h.pc b203e44 rfl rfl
    have z : Changed r k root 0x203e4b 12 (BitVec.ofInt 64 ((reg (stage r k) 15).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e4b : Site where
  pc := 0x203e4b
  step := fun s => s.set 0x203e50 0 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e50
      (mov_r32_imm32_effect_step 0x203e4b 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x203e4b 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b203e4b rfl rfl
    have z : Changed r k root 0x203e50 0 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203e50 : Site where
  pc := 0x203e50
  step := fun s => s.set 0x203e58 0 ((((s.g 0).setWidth 32) &&& (memLoad s.ram (s.g 12 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 12 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 none 0 (.d32 0x222af0)).addr (stage r k) 0x203e58 = s.g 12 + 0x222af0 := by
      change reg (stage r k) 12 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203e58
      (and_r32_m32_rex_effect_step_data 0x203e50 0x41 (by decide) 0 (.sib 12 none 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_rex_effect_exact_data 0x203e50 0x41 (by decide) 0 (.sib 12 none 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203e50 rfl rfl
    have z : Changed r k root 0x203e58 0 ((((reg (stage r k) 0).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.sib 12 none 0 (.d32 0x222af0)).addr (stage r k) 0x203e58) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i203e58 : Site where
  pc := 0x203e58
  step := fun s => s.set 0x203e5a 7 ((((s.g 7).setWidth 32) ^^^ ((s.g 7).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e5a
      (xor_r32_r32_effect_step 0x203e58 0xff (by decide))
      (xor_r32_r32_effect_exact 0x203e58 0xff (by decide))
      h.pc b203e58 rfl rfl
    have z : Changed r k root 0x203e5a 7 ((((reg (stage r k) 7).setWidth 32) ^^^ ((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e5a : Site where
  pc := 0x203e5a
  step := fun s => (s.go 0x203e5f).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e5f
      (cmp_eax_imm32_effect_step 0x203e5a 0x4000)
      (cmp_eax_imm32_effect_exact 0x203e5a 0x4000)
      h.pc b203e5a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203e5f : Site where
  pc := 0x203e5f
  step := fun s => s.set 0x203e63 7 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 7))
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e63
      (setcc_r8_rex_effect_step 0x203e5f 4 0x40 (by decide) 0xc7 (by decide) s.bit)
      (setcc_r8_rex_effect_exact 0x203e5f 4 0x40 (by decide) 0xc7 (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b203e5f rfl rfl
    have z : Changed r k root 0x203e63 7 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e63 : Site where
  pc := 0x203e63
  step := fun s => s.set 0x203e65 7 ((((s.g 7).setWidth 32) + 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e65
      (inc_r32_effect_step 0x203e63 0xc7 (by decide) (by decide))
      (inc_r32_effect_exact 0x203e63 0xc7 (by decide) (by decide))
      h.pc b203e63 rfl rfl
    have z : Changed r k root 0x203e65 7 ((((reg (stage r k) 7).setWidth 32) + 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e65 : Site where
  pc := 0x203e65
  step := fun s => s.set 0x203e67 2 ((((s.g 3).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e67
      (mov_r32_r32_effect_step 0x203e65 0xda (by decide))
      (mov_r32_r32_effect_exact 0x203e65 0xda (by decide))
      h.pc b203e65 rfl rfl
    have z : Changed r k root 0x203e67 2 ((((reg (stage r k) 3).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e67 : Site where
  pc := 0x203e67
  step := fun s => s.set 0x203e6d 2 ((((s.g 2).setWidth 32) &&& (0x403#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e6d
      (and_r32_imm32_effect_step 0x203e67 0xe2 0x403 (by decide) (by decide))
      (and_r32_imm32_effect_exact 0x203e67 0xe2 0x403 (by decide) (by decide))
      h.pc b203e67 rfl rfl
    have z : Changed r k root 0x203e6d 2 ((((reg (stage r k) 2).setWidth 32) &&& (0x403#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e6d : Site where
  pc := 0x203e6d
  step := fun s => s.set 0x203e70 6 ((((s.g 15).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e70
      (mov_r32_r32_rex_effect_step 0x203e6d 0x44 0xfe (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x203e6d 0x44 0xfe (by decide) (by decide))
      h.pc b203e6d rfl rfl
    have z : Changed r k root 0x203e70 6 ((((reg (stage r k) 15).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e70 : Site where
  pc := 0x203e70
  step := fun s => s.push 0x202160 0x203e75
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xffffe2eb b203e70 (by decide)) rfl

def i203e75 : Site where
  pc := 0x203e75
  step := fun s => (s.go 0x203e78).signal 8 (((s.g 0) &&& (s.g 0)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e78
      (test_r64_r64_effect_step 0x203e75 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203e75 0x48 0xc0 (by decide) (by decide))
      h.pc b203e75 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 0) &&& (reg (stage r k) 0)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i203e78 : Site where
  pc := 0x203e78
  step := fun s => s.go (if s.bit then 0x203ece else 0x203e7a)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 8 0x54 s.bit (u.cond g (by decide)) b203e78 (by decide))

def i203e7a : Site where
  pc := 0x203e7a
  step := fun s => (s.go 0x203e80).signal 4 (((((s.g 3).setWidth 32) &&& (0x200#32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e80
      (test_r32_imm32_effect_step 0x203e7a 0xc3 0x200 (by decide) (by decide))
      (test_r32_imm32_effect_exact 0x203e7a 0xc3 0x200 (by decide) (by decide))
      h.pc b203e7a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 3).setWidth 32) &&& (0x200#32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203e80 : Site where
  pc := 0x203e80
  step := fun s => s.go (if s.bit then 0x203eac else 0x203e82)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x2a s.bit (u.cond g (by decide)) b203e80 (by decide))

def i203e82 : Site where
  pc := 0x203e82
  step := fun s => (s.go 0x203e85).signal 4 (((((s.g 13).setWidth 32) &&& ((s.g 13).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e85
      (test_r32_r32_rex_effect_step 0x203e82 0x45 0xed (by decide) (by decide))
      (test_r32_r32_rex_effect_exact 0x203e82 0x45 0xed (by decide) (by decide))
      h.pc b203e82 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 13).setWidth 32) &&& ((reg (stage r k) 13).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203e85 : Site where
  pc := 0x203e85
  step := fun s => s.go (if (!s.bit) then 0x203eac else 0x203e87)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x25 (!s.bit) (u.ne g) b203e85 (by decide))

def i203e87 : Site where
  pc := 0x203e87
  step := fun s => s.set 0x203e8f 1 ((s.g 12 + 0x222af0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e8f
      (lea_r64_effect_step 0x203e87 0x49 (by decide) 1 (.sib 12 none 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x203e87 0x49 (by decide) 1 (.sib 12 none 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      h.pc b203e87 rfl rfl
    have z : Changed r k root 0x203e8f 1 ((reg (stage r k) 12 + 0x222af0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203e8f : Site where
  pc := 0x203e8f
  step := fun s => s.set 0x203e94 2 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e94
      (mov_r32_imm32_effect_step 0x203e8f 0xba (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x203e8f 0xba (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b203e8f rfl rfl
    have z : Changed r k root 0x203e94 2 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i203e94 : Site where
  pc := 0x203e94
  step := fun s => s.set 0x203e96 2 ((((s.g 2).setWidth 32) &&& (memLoad s.ram (s.g 1 + 0x0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 .none).addr (stage r k) 0x203e96 = s.g 1 + 0x0 := by
      change reg (stage r k) 1 + 0x0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203e96
      (and_r32_m32_effect_step_data 0x203e94 2 (.base 1 .none) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x203e94 2 (.base 1 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203e94 rfl rfl
    have z : Changed r k root 0x203e96 2 ((((reg (stage r k) 2).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 1 .none).addr (stage r k) 0x203e96) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i203e96 : Site where
  pc := 0x203e96
  step := fun s => (s.go 0x203e9c).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203e9c
      (cmp_r32_imm32_effect_step 0x203e96 0xfa 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x203e96 0xfa 0x4000 (by decide) (by decide))
      h.pc b203e96 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i203e9c : Site where
  pc := 0x203e9c
  step := fun s => s.go (if s.bit then 0x203eac else 0x203e9e)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xe s.bit (u.cond g (by decide)) b203e9c (by decide))

def i203e9e : Site where
  pc := 0x203e9e
  step := fun s => s.set 0x203ea1 7 ((((s.g 15).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ea1
      (mov_r32_r32_rex_effect_step 0x203e9e 0x44 0xff (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x203e9e 0x44 0xff (by decide) (by decide))
      h.pc b203e9e rfl rfl
    have z : Changed r k root 0x203ea1 7 ((((reg (stage r k) 15).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ea1 : Site where
  pc := 0x203ea1
  step := fun s => s.set 0x203ea4 15 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ea4
      (mov_r64_r64_effect_step 0x203ea1 0x49 0xc7 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203ea1 0x49 0xc7 (by decide) (by decide))
      h.pc b203ea1 rfl rfl
    have z : Changed r k root 0x203ea4 15 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ea4 : Site where
  pc := 0x203ea4
  step := fun s => s.push 0x203270 0x203ea9
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff3c7 b203ea4 (by decide)) rfl

def i203ea9 : Site where
  pc := 0x203ea9
  step := fun s => s.set 0x203eac 0 ((s.g 15))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203eac
      (mov_r64_r64_effect_step 0x203ea9 0x4c 0xf8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203ea9 0x4c 0xf8 (by decide) (by decide))
      h.pc b203ea9 rfl rfl
    have z : Changed r k root 0x203eac 0 ((reg (stage r k) 15)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203eac : Site where
  pc := 0x203eac
  step := fun s => s.set 0x203eae 0 ((((s.g 0).setWidth 32) + 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203eae
      (inc_r32_effect_step 0x203eac 0xc0 (by decide) (by decide))
      (inc_r32_effect_exact 0x203eac 0xc0 (by decide) (by decide))
      h.pc b203eac rfl rfl
    have z : Changed r k root 0x203eae 0 ((((reg (stage r k) 0).setWidth 32) + 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203eae : Site where
  pc := 0x203eae
  step := fun s => s.set 0x203eb2 1 ((memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64))
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffc8) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x203eb2 = s.g 5 + 0xffffffffffffffc8 := by
      change reg (stage r k) 5 + 0xffffffffffffffc8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x203eb2
      (mov_r64_m64_effect_step_data 0x203eae 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      (mov_r64_m64_effect_exact_data 0x203eae 0x48 (by decide) 1 (.base 5 (.d8 0xc8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b203eae rfl rfl
    have z : Changed r k root 0x203eb2 1 ((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x203eb2) 64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i203eb2 : Site where
  pc := 0x203eb2
  step := fun s => s.write 0x203ebb (s.g 14 + (s.g 1 <<< 2) + 0x308) ((s.g 0).setWidth 16)
  guard := fun s P => WritableBytes s (s.g 14 + (s.g 1 <<< 2) + 0x308) 2 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 14 (some 1) 2 (.d32 0x308)).addr (stage r k) 0x203ebb = s.g 14 + (s.g 1 <<< 2) + 0x308 := by
      change reg (stage r k) 14 + (reg (stage r k) 1 <<< 2) + 0x308 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203ebb ((reg (stage r k) 0).setWidth 16) wr
      (mov_m16_r16_rex_effect_step_data 0x203eb2 0x41 (by decide) 0 (.sib 14 (some 1) 2 (.d32 0x308)) (by decide) (by decide) (by decide))
      (mov_m16_r16_rex_effect_exact_data 0x203eb2 0x41 (by decide) 0 (.sib 14 (some 1) 2 (.d32 0x308)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203eb2 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM16R16Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203ebb : Site where
  pc := 0x203ebb
  step := fun s => s.set 0x203ebe 3 ((((s.g 3).setWidth 32) >>> 19).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ebe
      (shr_r32_imm8_effect_step 0x203ebb 0xeb 0x13 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x203ebb 0xeb 0x13 (by decide) (by decide))
      h.pc b203ebb rfl rfl
    have z : Changed r k root 0x203ebe 3 ((((reg (stage r k) 3).setWidth 32) >>> 19).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ebe : Site where
  pc := 0x203ebe
  step := fun s => s.set 0x203ec1 3 (mergeGPR 8 (((s.g 3).setWidth 8) &&& (0x1#8)) (s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ec1
      (and_r8_imm8_effect_step 0x203ebe 0xe3 0x1 (by decide) (by decide) (by decide))
      (and_r8_imm8_effect_exact 0x203ebe 0xe3 0x1 (by decide) (by decide) (by decide))
      h.pc b203ebe rfl rfl
    have z : Changed r k root 0x203ec1 3 (mergeGPR 8 (((reg (stage r k) 3).setWidth 8) &&& (0x1#8)) (reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ec1 : Site where
  pc := 0x203ec1
  step := fun s => s.write 0x203ec9 (s.g 14 + (s.g 1 <<< 2) + 0x30a) ((s.g 3).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 14 + (s.g 1 <<< 2) + 0x30a) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 14 (some 1) 2 (.d32 0x30a)).addr (stage r k) 0x203ec9 = s.g 14 + (s.g 1 <<< 2) + 0x30a := by
      change reg (stage r k) 14 + (reg (stage r k) 1 <<< 2) + 0x30a = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203ec9 ((reg (stage r k) 3).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x203ec1 0x41 (by decide) 3 (.sib 14 (some 1) 2 (.d32 0x30a)) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x203ec1 0x41 (by decide) 3 (.sib 14 (some 1) 2 (.d32 0x30a)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b203ec1 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i203ec9 : Site where
  pc := 0x203ec9
  step := fun s => s.set 0x203ecc 0 ((s.g 1))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ecc
      (mov_r64_r64_effect_step 0x203ec9 0x48 0xc8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203ec9 0x48 0xc8 (by decide) (by decide))
      h.pc b203ec9 rfl rfl
    have z : Changed r k root 0x203ecc 0 ((reg (stage r k) 1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ecc : Site where
  pc := 0x203ecc
  step := fun s => s.go 0x203efe
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x30 b203ecc (by decide))

def i203ece : Site where
  pc := 0x203ece
  step := fun s => (s.go 0x203ed1).signal 4 (((((s.g 13).setWidth 32) &&& ((s.g 13).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ed1
      (test_r32_r32_rex_effect_step 0x203ece 0x45 0xed (by decide) (by decide))
      (test_r32_r32_rex_effect_exact 0x203ece 0x45 0xed (by decide) (by decide))
      h.pc b203ece rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 13).setWidth 32) &&& ((reg (stage r k) 13).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i203ed1 : Site where
  pc := 0x203ed1
  step := fun s => s.go (if s.bit then 0x203efe else 0x203ed3)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x2b s.bit (u.cond g (by decide)) b203ed1 (by decide))

def i203ed3 : Site where
  pc := 0x203ed3
  step := fun s => s.write 0x203edf (s.g 12 + 0x222afc) (0x0#32)
  guard := fun s P => WritableBytes s (s.g 12 + 0x222afc) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 none 0 (.d32 0x222afc)).addr (stage r k) 0x203edf = s.g 12 + 0x222afc := by
      change reg (stage r k) 12 + 0x222afc = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x203edf (0x0#32) wr
      (mov_m32_imm32_rex_effect_step_data 0x203ed3 0x41 (by decide) (.sib 12 none 0 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      (mov_m32_imm32_rex_effect_exact_data 0x203ed3 0x41 (by decide) (.sib 12 none 0 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b203ed3 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i203edf : Site where
  pc := 0x203edf
  step := fun s => s.set 0x203ee2 7 ((((s.g 15).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ee2
      (mov_r32_r32_rex_effect_step 0x203edf 0x44 0xff (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x203edf 0x44 0xff (by decide) (by decide))
      h.pc b203edf rfl rfl
    have z : Changed r k root 0x203ee2 7 ((((reg (stage r k) 15).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ee2 : Site where
  pc := 0x203ee2
  step := fun s => s.set 0x203ee5 3 ((s.g 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ee5
      (mov_r64_r64_effect_step 0x203ee2 0x48 0xc3 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203ee2 0x48 0xc3 (by decide) (by decide))
      h.pc b203ee2 rfl rfl
    have z : Changed r k root 0x203ee5 3 ((reg (stage r k) 0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ee5 : Site where
  pc := 0x203ee5
  step := fun s => s.push 0x2032e0 0x203eea
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff3f6 b203ee5 (by decide)) rfl

def i203eea : Site where
  pc := 0x203eea
  step := fun s => s.set 0x203eed 0 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203eed
      (mov_r64_r64_effect_step 0x203eea 0x48 0xd8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203eea 0x48 0xd8 (by decide) (by decide))
      h.pc b203eea rfl rfl
    have z : Changed r k root 0x203eed 0 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203eed : Site where
  pc := 0x203eed
  step := fun s => s.go 0x203efe
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xf b203eed (by decide))

def i203eef : Site where
  pc := 0x203eef
  step := fun s => s.set 0x203ef2 13 ((((s.g 13).setWidth 32) ^^^ ((s.g 13).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ef2
      (xor_r32_r32_rex_effect_step 0x203eef 0x45 0xed (by decide) (by decide))
      (xor_r32_r32_rex_effect_exact 0x203eef 0x45 0xed (by decide) (by decide))
      h.pc b203eef rfl rfl
    have z : Changed r k root 0x203ef2 13 ((((reg (stage r k) 13).setWidth 32) ^^^ ((reg (stage r k) 13).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203ef2 : Site where
  pc := 0x203ef2
  step := fun s => (s.go 0x203ef5).signal 8 (((s.g 0) &&& (s.g 0)).msb)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ef5
      (test_r64_r64_effect_step 0x203ef2 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x203ef2 0x48 0xc0 (by decide) (by decide))
      h.pc b203ef2 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).SF = ((reg (stage r k) 0) &&& (reg (stage r k) 0)).msb := e.flags.2.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).SF = _
    rw [f]
    exact (by rw [u.regs])

def i203ef5 : Site where
  pc := 0x203ef5
  step := fun s => (s.set 0x203ef8 2 ((s.g 12))).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203ef8
      (mov_r64_r64_effect_step 0x203ef5 0x4c 0xe2 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x203ef5 0x4c 0xe2 (by decide) (by decide))
      h.pc b203ef5 rfl rfl
    have z : Changed r k root 0x203ef8 2 ((reg (stage r k) 12)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i203ef8 : Site where
  pc := 0x203ef8
  step := fun s => s.go (if (!s.bit) then 0x203e3c else 0x203efe)
  guard := fun s _ => s.test = 8
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 9 0xffffff3e (!s.bit) (u.ns g) b203ef8 (by decide))

def i203efe : Site where
  pc := 0x203efe
  step := fun s => s.set 0x203f02 4 ((s.g 4) + (0x18#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x203f02
      (add_r64_imm8_effect_step 0x203efe 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x203efe 0x48 0xc4 0x18 (by decide) (by decide) (by decide))
      h.pc b203efe rfl rfl
    have z : Changed r k root 0x203f02 4 ((reg (stage r k) 4) + (0x18#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i203f02 : Site where
  pc := 0x203f02
  step := fun s => s.pop 0x203f03 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b203f02)

def i203f03 : Site where
  pc := 0x203f03
  step := fun s => s.pop 0x203f05 12
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5c (by unfold PopOpcode; decide) (by decide) b203f03)

def i203f05 : Site where
  pc := 0x203f05
  step := fun s => s.pop 0x203f07 13
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b203f05)

def i203f07 : Site where
  pc := 0x203f07
  step := fun s => s.pop 0x203f09 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b203f07)

def i203f09 : Site where
  pc := 0x203f09
  step := fun s => s.pop 0x203f0b 15
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5f (by unfold PopOpcode; decide) (by decide) b203f09)

def i203f0b : Site where
  pc := 0x203f0b
  step := fun s => s.pop 0x203f0c 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b203f0b)

def i203f0c : Site where
  pc := 0x203f0c
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b203f0c) rfl

def i2047c0 : Site where
  pc := 0x2047c0
  step := fun s => (s.go 0x2047c7).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x2047c7 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2047c7
      (cmp_m32_imm8_effect_step_data 0x2047c0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x2047c0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b2047c0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x2047c7) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2047c7 : Site where
  pc := 0x2047c7
  step := fun s => s.go (if s.bit then 0x2047f6 else 0x2047c9)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x2d s.bit (u.cond g (by decide)) b2047c7 (by decide))

def i2047c9 : Site where
  pc := 0x2047c9
  step := fun s => s.push 0x2047ca (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b2047c9) (u.regs _)

def i2047ca : Site where
  pc := 0x2047ca
  step := fun s => s.set 0x2047cd 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047cd
      (mov_r64_r64_effect_step 0x2047ca 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2047ca 0x48 0xe5 (by decide) (by decide))
      h.pc b2047ca rfl rfl
    have z : Changed r k root 0x2047cd 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047cd : Site where
  pc := 0x2047cd
  step := fun s => s.push 0x2047ce (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b2047cd) (u.regs _)

def i2047ce : Site where
  pc := 0x2047ce
  step := fun s => s.push 0x2047cf (s.g 0)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x50 (by unfold PushOpcode; decide) b2047ce) (u.regs _)

def i2047cf : Site where
  pc := 0x2047cf
  step := fun s => s.set 0x2047d3 1 ((s.g 5 + 0xfffffffffffffff0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047d3
      (lea_r64_effect_step 0x2047cf 0x48 (by decide) 1 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2047cf 0x48 (by decide) 1 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      h.pc b2047cf rfl rfl
    have z : Changed r k root 0x2047d3 1 ((reg (stage r k) 5 + 0xfffffffffffffff0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047d3 : Site where
  pc := 0x2047d3
  step := fun s => s.set 0x2047d7 8 ((s.g 5 + 0xfffffffffffffff4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047d7
      (lea_r64_effect_step 0x2047d3 0x4c (by decide) 0 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x2047d3 0x4c (by decide) 0 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      h.pc b2047d3 rfl rfl
    have z : Changed r k root 0x2047d7 8 ((reg (stage r k) 5 + 0xfffffffffffffff4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047d7 : Site where
  pc := 0x2047d7
  step := fun s => s.set 0x2047dc 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047dc
      (mov_r32_imm32_effect_step 0x2047d7 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x2047d7 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b2047d7 rfl rfl
    have z : Changed r k root 0x2047dc 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2047dc : Site where
  pc := 0x2047dc
  step := fun s => s.set 0x2047e2 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047e2
      (mov_r32_imm32_rex_effect_step 0x2047dc 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x2047dc 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b2047dc rfl rfl
    have z : Changed r k root 0x2047e2 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2047e2 : Site where
  pc := 0x2047e2
  step := fun s => s.set 0x2047e5 3 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047e5
      (mov_r64_r64_effect_step 0x2047e2 0x48 0xfb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2047e2 0x48 0xfb (by decide) (by decide))
      h.pc b2047e2 rfl rfl
    have z : Changed r k root 0x2047e5 3 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047e5 : Site where
  pc := 0x2047e5
  step := fun s => s.push 0x203f10 0x2047ea
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff726 b2047e5 (by decide)) rfl

def i2047ea : Site where
  pc := 0x2047ea
  step := fun s => (s.go 0x2047ed).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047ed
      (test_r64_r64_effect_step 0x2047ea 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x2047ea 0x48 0xc0 (by decide) (by decide))
      h.pc b2047ea rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2047ed : Site where
  pc := 0x2047ed
  step := fun s => s.go (if s.bit then 0x2047fe else 0x2047ef)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xf s.bit (u.cond g (by decide)) b2047ed (by decide))

def i2047ef : Site where
  pc := 0x2047ef
  step := fun s => s.set 0x2047f3 4 ((s.g 4) + (0x8#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2047f3
      (add_r64_imm8_effect_step 0x2047ef 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x2047ef 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
      h.pc b2047ef rfl rfl
    have z : Changed r k root 0x2047f3 4 ((reg (stage r k) 4) + (0x8#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2047f3 : Site where
  pc := 0x2047f3
  step := fun s => s.pop 0x2047f4 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b2047f3)

def i2047f4 : Site where
  pc := 0x2047f4
  step := fun s => s.pop 0x2047f5 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b2047f4)

def i2047f5 : Site where
  pc := 0x2047f5
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b2047f5) rfl

def i2047fe : Site where
  pc := 0x2047fe
  step := fun s => s.set 0x204801 7 (((memLoad s.ram (s.g 5 + 0xfffffffffffffff4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xfffffffffffffff4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xf4)).addr (stage r k) 0x204801 = s.g 5 + 0xfffffffffffffff4 := by
      change reg (stage r k) 5 + 0xfffffffffffffff4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204801
      (mov_r32_m32_low_effect_step_data 0x2047fe 7 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2047fe 7 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2047fe rfl rfl
    have z : Changed r k root 0x204801 7 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xf4)).addr (stage r k) 0x204801) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204801 : Site where
  pc := 0x204801
  step := fun s => s.set 0x204806 0 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204806
      (mov_r32_imm32_effect_step 0x204801 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x204801 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b204801 rfl rfl
    have z : Changed r k root 0x204806 0 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204806 : Site where
  pc := 0x204806
  step := fun s => (s.go 0x204809).signal 4 (condHolds 4 (cmpSpec (s.g 7) (s.g 0)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204809
      (cmp_r64_r64_effect_step 0x204806 0x48 0xc7 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x204806 0x48 0xc7 (by decide) (by decide))
      h.pc b204806 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 7) (reg (stage r k) 0) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204809 : Site where
  pc := 0x204809
  step := fun s => s.go (if s.bit then 0x2048e8 else 0x20480f)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xd9 s.bit (u.cond g (by decide)) b204809 (by decide))

def i20480f : Site where
  pc := 0x20480f
  step := fun s => s.set 0x204816 1 (BitVec.ofInt 64 ((s.g 7).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204816
      (imul_r64_r64_imm32_effect_step 0x20480f 0x48 (by decide) 0xcf (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x20480f 0x48 (by decide) 0xcf (by decide) 0x2068)
      h.pc b20480f rfl rfl
    have z : Changed r k root 0x204816 1 (BitVec.ofInt 64 ((reg (stage r k) 7).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204816 : Site where
  pc := 0x204816
  step := fun s => s.set 0x20481b 2 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20481b
      (mov_r32_imm32_effect_step 0x204816 0xba (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204816 0xba (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204816 rfl rfl
    have z : Changed r k root 0x20481b 2 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20481b : Site where
  pc := 0x20481b
  step := fun s => s.set 0x204821 2 ((((s.g 2).setWidth 32) &&& (memLoad s.ram (s.g 1 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 1 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x204821 = s.g 1 + 0x222af0 := by
      change reg (stage r k) 1 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204821
      (and_r32_m32_effect_step_data 0x20481b 2 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x20481b 2 (.base 1 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20481b rfl rfl
    have z : Changed r k root 0x204821 2 ((((reg (stage r k) 2).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 1 (.d32 0x222af0)).addr (stage r k) 0x204821) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204821 : Site where
  pc := 0x204821
  step := fun s => s.set 0x204828 0 ((0xffffffffffffffec#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204828
      (mov_r64_imm32_effect_step 0x204821 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      (mov_r64_imm32_effect_exact 0x204821 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      h.pc b204821 rfl rfl
    have z : Changed r k root 0x204828 0 ((0xffffffffffffffec#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204828 : Site where
  pc := 0x204828
  step := fun s => (s.go 0x20482e).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20482e
      (cmp_r32_imm32_effect_step 0x204828 0xfa 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204828 0xfa 0x4000 (by decide) (by decide))
      h.pc b204828 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i20482e : Site where
  pc := 0x20482e
  step := fun s => s.go (if (!s.bit) then 0x2047ef else 0x204830)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xbf (!s.bit) (u.ne g) b20482e (by decide))

def i204830 : Site where
  pc := 0x204830
  step := fun s => s.set 0x204837 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204837
      (mov_r64_imm32_effect_step 0x204830 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x204830 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b204830 rfl rfl
    have z : Changed r k root 0x204837 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204837 : Site where
  pc := 0x204837
  step := fun s => (s.go 0x20483a).signal 4 ((((s.g 7) &&& (s.g 7)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20483a
      (test_r64_r64_effect_step 0x204837 0x48 0xff (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204837 0x48 0xff (by decide) (by decide))
      h.pc b204837 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 7) &&& (reg (stage r k) 7)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20483a : Site where
  pc := 0x20483a
  step := fun s => s.go (if s.bit then 0x2047ef else 0x20483c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xb3 s.bit (u.cond g (by decide)) b20483a (by decide))

def i20483c : Site where
  pc := 0x20483c
  step := fun s => (s.go 0x204843).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (0x629400) 8) (0x0#8)))
  guard := fun s _ => Readable s (0x629400) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x424bbd).addr (stage r k) 0x204843 = 0x629400 := by
      change 0x629400 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204843
      (cmp_m8_imm8_effect_step_data 0x20483c (.rip 0x424bbd) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_effect_exact_data 0x20483c (.rip 0x424bbd) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b20483c rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip 0x424bbd).addr (stage r k) 0x204843) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204843 : Site where
  pc := 0x204843
  step := fun s => s.go (if s.bit then 0x2047ef else 0x204845)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xaa s.bit (u.cond g (by decide)) b204843 (by decide))

def i204845 : Site where
  pc := 0x204845
  step := fun s => s.set 0x204848 0 (((memLoad s.ram (s.g 5 + 0xfffffffffffffff0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xfffffffffffffff0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xf0)).addr (stage r k) 0x204848 = s.g 5 + 0xfffffffffffffff0 := by
      change reg (stage r k) 5 + 0xfffffffffffffff0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204848
      (mov_r32_m32_low_effect_step_data 0x204845 0 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204845 0 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204845 rfl rfl
    have z : Changed r k root 0x204848 0 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xf0)).addr (stage r k) 0x204848) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204848 : Site where
  pc := 0x204848
  step := fun s => s.set 0x20484f 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20484f
      (imul_r64_r64_imm32_effect_step 0x204848 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204848 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b204848 rfl rfl
    have z : Changed r k root 0x20484f 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20484f : Site where
  pc := 0x20484f
  step := fun s => s.set 0x204855 2 (((memLoad s.ram (s.g 0 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x204855 = s.g 0 + 0x222af4 := by
      change reg (stage r k) 0 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204855
      (mov_r32_m32_low_effect_step_data 0x20484f 2 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20484f 2 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20484f rfl rfl
    have z : Changed r k root 0x204855 2 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x204855) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204855 : Site where
  pc := 0x204855
  step := fun s => s.set 0x20485b 0 (((memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x20485b = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x20485b
      (mov_r32_m32_low_effect_step_data 0x204855 0 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204855 0 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204855 rfl rfl
    have z : Changed r k root 0x20485b 0 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x20485b) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i20485b : Site where
  pc := 0x20485b
  step := fun s => s.set 0x20485d 6 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20485d
      (mov_r32_r32_effect_step 0x20485b 0xc6 (by decide))
      (mov_r32_r32_effect_exact 0x20485b 0xc6 (by decide))
      h.pc b20485b rfl rfl
    have z : Changed r k root 0x20485d 6 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20485d : Site where
  pc := 0x20485d
  step := fun s => s.set 0x204860 6 ((((s.g 6).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204860
      (shr_r32_imm8_effect_step 0x20485d 0xee 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x20485d 0xee 0x6 (by decide) (by decide))
      h.pc b20485d rfl rfl
    have z : Changed r k root 0x204860 6 ((((reg (stage r k) 6).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204860 : Site where
  pc := 0x204860
  step := fun s => (s.go 0x204866).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (memLoad s.ram (s.g 3 + 0x2bc) 32)))
  guard := fun s _ => Readable s (s.g 3 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x204866 = s.g 3 + 0x2bc := by
      change reg (stage r k) 3 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204866
      (cmp_r32_m32_effect_step_data 0x204860 2 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (cmp_r32_m32_effect_exact_data 0x204860 2 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204860 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x204866) 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204866 : Site where
  pc := 0x204866
  step := fun s => s.set 0x204869 6 ((if (!s.bit) then ((s.g 0).setWidth 32) else ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204869
      (cmov_r32_r32_effect_step 0x204866 5 0xf0 (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x204866 5 0xf0 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b204866 rfl rfl
    have z : Changed r k root 0x204869 6 ((if (!s.bit) then ((reg (stage r k) 0).setWidth 32) else ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204869 : Site where
  pc := 0x204869
  step := fun s => s.set 0x20486b 6 ((~~~((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20486b
      (not_r32_effect_step 0x204869 0xd6 (by decide) (by decide))
      (not_r32_effect_exact 0x204869 0xd6 (by decide) (by decide))
      h.pc b204869 rfl rfl
    have z : Changed r k root 0x20486b 6 ((~~~((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20486b : Site where
  pc := 0x20486b
  step := fun s => s.set 0x204872 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204872
      (mov_r64_imm32_effect_step 0x20486b 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x20486b 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b20486b rfl rfl
    have z : Changed r k root 0x204872 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204872 : Site where
  pc := 0x204872
  step := fun s => (s.go 0x204876).signal 4 (((((s.g 6).setWidth 8) &&& (0x3#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204876
      (test_r8_imm8_effect_step 0x204872 0x40 0xc6 0x3 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x204872 0x40 0xc6 0x3 (by decide) (by decide) (by decide))
      h.pc b204872 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 6).setWidth 8) &&& (0x3#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204876 : Site where
  pc := 0x204876
  step := fun s => s.go (if (!s.bit) then 0x2047ef else 0x20487c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xffffff73 (!s.bit) (u.ne g) b204876 (by decide))

def i20487c : Site where
  pc := 0x20487c
  step := fun s => s.set 0x20487e 2 (mergeGPR 8 ((0x1#8)) (s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20487e
      (mov_r8_imm8_effect_step 0x20487c 0xb2 (by decide) 0x1)
      (mov_r8_imm8_effect_exact 0x20487c 0xb2 (by decide) 0x1)
      h.pc b20487c rfl rfl
    have z : Changed r k root 0x20487e 2 (mergeGPR 8 ((0x1#8)) (reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20487e : Site where
  pc := 0x20487e
  step := fun s => s.set 0x204883 6 (((0x1#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204883
      (mov_r32_imm32_effect_step 0x20487e 0xbe (by unfold MovImmOpcode; decide) 0x1)
      (mov_r32_imm32_effect_exact 0x20487e 0xbe (by unfold MovImmOpcode; decide) 0x1)
      h.pc b20487e rfl rfl
    have z : Changed r k root 0x204883 6 (((0x1#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204883 : Site where
  pc := 0x204883
  step := fun s => s.set 0x204888 0 (((0x224b64#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204888
      (mov_r32_imm32_effect_step 0x204883 0xb8 (by unfold MovImmOpcode; decide) 0x224b64)
      (mov_r32_imm32_effect_exact 0x204883 0xb8 (by unfold MovImmOpcode; decide) 0x224b64)
      h.pc b204883 rfl rfl
    have z : Changed r k root 0x204888 0 (((0x224b64#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204888 : Site where
  pc := 0x204888
  step := fun s => s.go 0x2048b0
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0x26 b204888 (by decide))

def i204890 : Site where
  pc := 0x204890
  step := fun s => (s.go 0x204897).signal 2 (condHolds 2 (cmpSpec (s.g 6) (0xff#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204897
      (cmp_r64_imm32_effect_step 0x204890 0x48 0xfe 0xff (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x204890 0x48 0xfe 0xff (by decide) (by decide) (by decide))
      h.pc b204890 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 6) (0xff#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 2 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204897 : Site where
  pc := 0x204897
  step := fun s => (s.set 0x20489b 8 ((s.g 6 + 0x1))).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20489b
      (lea_r64_effect_step 0x204897 0x4c (by decide) 0 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204897 0x4c (by decide) 0 (.base 6 (.d8 0x1)) (by decide) (by decide) (by decide))
      h.pc b204897 rfl rfl
    have z : Changed r k root 0x20489b 8 ((reg (stage r k) 6 + 0x1)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (by rw [u.regs])) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i20489b : Site where
  pc := 0x20489b
  step := fun s => s.set 0x20489e 2 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (s.g 2))
  guard := fun s _ => s.test = 2
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20489e
      (setcc_r8_effect_step 0x20489b 2 0xc2 (by decide) (by decide) s.bit)
      (setcc_r8_effect_exact 0x20489b 2 0xc2 (by decide) (by decide) s.bit)
      ⟨h.pc,(u.cond g (by decide))⟩ b20489b rfl rfl
    have z : Changed r k root 0x20489e 2 (mergeGPR 8 (if s.bit then 1#8 else 0#8) (reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20489e : Site where
  pc := 0x20489e
  step := fun s => s.set 0x2048a4 0 ((s.g 0) + (0x2068#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2048a4
      (add_rax_imm32_effect_step 0x20489e 0x48 0x2068 (by decide))
      (add_rax_imm32_effect_exact 0x20489e 0x48 0x2068 (by decide))
      h.pc b20489e rfl rfl
    have z : Changed r k root 0x2048a4 0 ((reg (stage r k) 0) + (0x2068#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2048a4 : Site where
  pc := 0x2048a4
  step := fun s => s.set 0x2048a7 6 ((s.g 8))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2048a7
      (mov_r64_r64_effect_step 0x2048a4 0x4c 0xc6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x2048a4 0x4c 0xc6 (by decide) (by decide))
      h.pc b2048a4 rfl rfl
    have z : Changed r k root 0x2048a7 6 ((reg (stage r k) 8)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2048a7 : Site where
  pc := 0x2048a7
  step := fun s => (s.go 0x2048ae).signal 4 (condHolds 4 (cmpSpec (s.g 8) (0x100#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2048ae
      (cmp_r64_imm32_effect_step 0x2048a7 0x49 0xf8 0x100 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x2048a7 0x49 0xf8 0x100 (by decide) (by decide) (by decide))
      h.pc b2048a7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 8) (0x100#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2048ae : Site where
  pc := 0x2048ae
  step := fun s => s.go (if s.bit then 0x2048c1 else 0x2048b0)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x11 s.bit (u.cond g (by decide)) b2048ae (by decide))

def i2048b0 : Site where
  pc := 0x2048b0
  step := fun s => (s.go 0x2048b5).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0xffffffffffffffe4) 64) (0x0#64)))
  guard := fun s _ => Readable s (s.g 0 + 0xffffffffffffffe4) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d8 0xe4)).addr (stage r k) 0x2048b5 = s.g 0 + 0xffffffffffffffe4 := by
      change reg (stage r k) 0 + 0xffffffffffffffe4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2048b5
      (cmp_m64_imm8_effect_step_data 0x2048b0 0x48 (by decide) (.base 0 (.d8 0xe4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m64_imm8_effect_exact_data 0x2048b0 0x48 (by decide) (.base 0 (.d8 0xe4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b2048b0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d8 0xe4)).addr (stage r k) 0x2048b5) 64) (0x0#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i2048b5 : Site where
  pc := 0x2048b5
  step := fun s => s.go (if s.bit then 0x204890 else 0x2048b7)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xd9 s.bit (u.cond g (by decide)) b2048b5 (by decide))

def i2048b7 : Site where
  pc := 0x2048b7
  step := fun s => (s.go 0x2048ba).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x0) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 0 + 0x0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 .none).addr (stage r k) 0x2048ba = s.g 0 + 0x0 := by
      change reg (stage r k) 0 + 0x0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2048ba
      (cmp_m32_imm8_effect_step_data 0x2048b7 (.base 0 .none) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x2048b7 (.base 0 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b2048b7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 .none).addr (stage r k) 0x2048ba) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2048ba : Site where
  pc := 0x2048ba
  step := fun s => s.go (if s.bit then 0x204890 else 0x2048bc)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xd4 s.bit (u.cond g (by decide)) b2048ba (by decide))

def i2048bc : Site where
  pc := 0x2048bc
  step := fun s => (s.go 0x2048bf).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0xfffffffffffffffc) 32) ((s.g 7).setWidth 32)))
  guard := fun s _ => Readable s (s.g 0 + 0xfffffffffffffffc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d8 0xfc)).addr (stage r k) 0x2048bf = s.g 0 + 0xfffffffffffffffc := by
      change reg (stage r k) 0 + 0xfffffffffffffffc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2048bf
      (cmp_m32_r32_effect_step_data 0x2048bc 7 (.base 0 (.d8 0xfc)) (by decide) (by decide) (by decide))
      (cmp_m32_r32_effect_exact_data 0x2048bc 7 (.base 0 (.d8 0xfc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2048bc rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d8 0xfc)).addr (stage r k) 0x2048bf) 32) ((reg (stage r k) 7).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i2048bf : Site where
  pc := 0x2048bf
  step := fun s => s.go (if (!s.bit) then 0x204890 else 0x2048c1)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xcf (!s.bit) (u.ne g) b2048bf (by decide))

def i2048c1 : Site where
  pc := 0x2048c1
  step := fun s => s.set 0x2048c8 0 ((0xffffffffffffffd9#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2048c8
      (mov_r64_imm32_effect_step 0x2048c1 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffd9)
      (mov_r64_imm32_effect_exact 0x2048c1 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffd9)
      h.pc b2048c1 rfl rfl
    have z : Changed r k root 0x2048c8 0 ((0xffffffffffffffd9#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2048c8 : Site where
  pc := 0x2048c8
  step := fun s => (s.go 0x2048cb).signal 4 (((((s.g 2).setWidth 8) &&& (0x1#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2048cb
      (test_r8_imm8_low_effect_step 0x2048c8 0xc2 0x1 (by decide) (by decide) (by decide))
      (test_r8_imm8_low_effect_exact 0x2048c8 0xc2 0x1 (by decide) (by decide) (by decide))
      h.pc b2048c8 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 2).setWidth 8) &&& (0x1#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i2048cb : Site where
  pc := 0x2048cb
  step := fun s => s.go (if (!s.bit) then 0x2047ef else 0x2048d1)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xffffff1e (!s.bit) (u.ne g) b2048cb (by decide))

def i2048d1 : Site where
  pc := 0x2048d1
  step := fun s => s.write 0x2048dc (s.g 1 + 0x222af8) (0x0#64)
  guard := fun s P => WritableBytes s (s.g 1 + 0x222af8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 1 (.d32 0x222af8)).addr (stage r k) 0x2048dc = s.g 1 + 0x222af8 := by
      change reg (stage r k) 1 + 0x222af8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x2048dc (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x2048d1 0x48 (by decide) (.base 1 (.d32 0x222af8)) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x2048d1 0x48 (by decide) (.base 1 (.d32 0x222af8)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b2048d1 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i2048dc : Site where
  pc := 0x2048dc
  step := fun s => s.push 0x2032e0 0x2048e1
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xffffe9ff b2048dc (by decide)) rfl

def i2048e1 : Site where
  pc := 0x2048e1
  step := fun s => s.set 0x2048e3 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2048e3
      (xor_r32_r32_effect_step 0x2048e1 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x2048e1 0xc0 (by decide))
      h.pc b2048e1 rfl rfl
    have z : Changed r k root 0x2048e3 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2048e3 : Site where
  pc := 0x2048e3
  step := fun s => s.go 0x2047ef
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xffffff07 b2048e3 (by decide))

def i2048e8 : Site where
  pc := 0x2048e8
  step := fun s => s.set 0x2048ef 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2048ef
      (mov_r64_imm32_effect_step 0x2048e8 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x2048e8 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b2048e8 rfl rfl
    have z : Changed r k root 0x2048ef 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2048ef : Site where
  pc := 0x2048ef
  step := fun s => s.go 0x2047ef
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffefb b2048ef (by decide))

def i204960 : Site where
  pc := 0x204960
  step := fun s => (s.go 0x204967).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204967 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204967
      (cmp_m32_imm8_effect_step_data 0x204960 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204960 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204960 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204967) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204967 : Site where
  pc := 0x204967
  step := fun s => s.go (if s.bit then 0x204996 else 0x204969)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x2d s.bit (u.cond g (by decide)) b204967 (by decide))

def i204969 : Site where
  pc := 0x204969
  step := fun s => s.push 0x20496a (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204969) (u.regs _)

def i20496a : Site where
  pc := 0x20496a
  step := fun s => s.set 0x20496d 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20496d
      (mov_r64_r64_effect_step 0x20496a 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x20496a 0x48 0xe5 (by decide) (by decide))
      h.pc b20496a rfl rfl
    have z : Changed r k root 0x20496d 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i20496d : Site where
  pc := 0x20496d
  step := fun s => s.push 0x20496e (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b20496d) (u.regs _)

def i20496e : Site where
  pc := 0x20496e
  step := fun s => s.push 0x20496f (s.g 0)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x50 (by unfold PushOpcode; decide) b20496e) (u.regs _)

def i20496f : Site where
  pc := 0x20496f
  step := fun s => s.set 0x204973 1 ((s.g 5 + 0xfffffffffffffff0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204973
      (lea_r64_effect_step 0x20496f 0x48 (by decide) 1 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x20496f 0x48 (by decide) 1 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      h.pc b20496f rfl rfl
    have z : Changed r k root 0x204973 1 ((reg (stage r k) 5 + 0xfffffffffffffff0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204973 : Site where
  pc := 0x204973
  step := fun s => s.set 0x204977 8 ((s.g 5 + 0xfffffffffffffff4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204977
      (lea_r64_effect_step 0x204973 0x4c (by decide) 0 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204973 0x4c (by decide) 0 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      h.pc b204973 rfl rfl
    have z : Changed r k root 0x204977 8 ((reg (stage r k) 5 + 0xfffffffffffffff4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204977 : Site where
  pc := 0x204977
  step := fun s => s.set 0x20497c 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20497c
      (mov_r32_imm32_effect_step 0x204977 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x204977 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b204977 rfl rfl
    have z : Changed r k root 0x20497c 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i20497c : Site where
  pc := 0x20497c
  step := fun s => s.set 0x204982 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204982
      (mov_r32_imm32_rex_effect_step 0x20497c 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x20497c 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b20497c rfl rfl
    have z : Changed r k root 0x204982 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204982 : Site where
  pc := 0x204982
  step := fun s => s.set 0x204985 3 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204985
      (mov_r64_r64_effect_step 0x204982 0x48 0xfb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204982 0x48 0xfb (by decide) (by decide))
      h.pc b204982 rfl rfl
    have z : Changed r k root 0x204985 3 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204985 : Site where
  pc := 0x204985
  step := fun s => s.push 0x203f10 0x20498a
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff586 b204985 (by decide)) rfl

def i20498a : Site where
  pc := 0x20498a
  step := fun s => (s.go 0x20498d).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x20498d
      (test_r64_r64_effect_step 0x20498a 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x20498a 0x48 0xc0 (by decide) (by decide))
      h.pc b20498a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i20498d : Site where
  pc := 0x20498d
  step := fun s => s.go (if s.bit then 0x20499e else 0x20498f)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xf s.bit (u.cond g (by decide)) b20498d (by decide))

def i20498f : Site where
  pc := 0x20498f
  step := fun s => s.set 0x204993 4 ((s.g 4) + (0x8#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204993
      (add_r64_imm8_effect_step 0x20498f 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x20498f 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
      h.pc b20498f rfl rfl
    have z : Changed r k root 0x204993 4 ((reg (stage r k) 4) + (0x8#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204993 : Site where
  pc := 0x204993
  step := fun s => s.pop 0x204994 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b204993)

def i204994 : Site where
  pc := 0x204994
  step := fun s => s.pop 0x204995 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b204994)

def i204995 : Site where
  pc := 0x204995
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b204995) rfl

def i20499e : Site where
  pc := 0x20499e
  step := fun s => s.set 0x2049a1 1 (((memLoad s.ram (s.g 5 + 0xfffffffffffffff4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xfffffffffffffff4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xf4)).addr (stage r k) 0x2049a1 = s.g 5 + 0xfffffffffffffff4 := by
      change reg (stage r k) 5 + 0xfffffffffffffff4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2049a1
      (mov_r32_m32_low_effect_step_data 0x20499e 1 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x20499e 1 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b20499e rfl rfl
    have z : Changed r k root 0x2049a1 1 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xf4)).addr (stage r k) 0x2049a1) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2049a1 : Site where
  pc := 0x2049a1
  step := fun s => s.set 0x2049a6 0 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049a6
      (mov_r32_imm32_effect_step 0x2049a1 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x2049a1 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b2049a1 rfl rfl
    have z : Changed r k root 0x2049a6 0 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2049a6 : Site where
  pc := 0x2049a6
  step := fun s => (s.go 0x2049a9).signal 4 (condHolds 4 (cmpSpec (s.g 1) (s.g 0)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049a9
      (cmp_r64_r64_effect_step 0x2049a6 0x48 0xc1 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x2049a6 0x48 0xc1 (by decide) (by decide))
      h.pc b2049a6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (reg (stage r k) 0) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i2049a9 : Site where
  pc := 0x2049a9
  step := fun s => s.go (if s.bit then 0x204a72 else 0x2049af)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xc3 s.bit (u.cond g (by decide)) b2049a9 (by decide))

def i2049af : Site where
  pc := 0x2049af
  step := fun s => s.set 0x2049b6 2 (BitVec.ofInt 64 ((s.g 1).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049b6
      (imul_r64_r64_imm32_effect_step 0x2049af 0x48 (by decide) 0xd1 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x2049af 0x48 (by decide) 0xd1 (by decide) 0x2068)
      h.pc b2049af rfl rfl
    have z : Changed r k root 0x2049b6 2 (BitVec.ofInt 64 ((reg (stage r k) 1).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2049b6 : Site where
  pc := 0x2049b6
  step := fun s => s.set 0x2049bb 6 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049bb
      (mov_r32_imm32_effect_step 0x2049b6 0xbe (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x2049b6 0xbe (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b2049b6 rfl rfl
    have z : Changed r k root 0x2049bb 6 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2049bb : Site where
  pc := 0x2049bb
  step := fun s => s.set 0x2049c1 6 ((((s.g 6).setWidth 32) &&& (memLoad s.ram (s.g 2 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x2049c1 = s.g 2 + 0x222af0 := by
      change reg (stage r k) 2 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2049c1
      (and_r32_m32_effect_step_data 0x2049bb 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x2049bb 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2049bb rfl rfl
    have z : Changed r k root 0x2049c1 6 ((((reg (stage r k) 6).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x2049c1) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i2049c1 : Site where
  pc := 0x2049c1
  step := fun s => s.set 0x2049c8 0 ((0xffffffffffffffeb#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049c8
      (mov_r64_imm32_effect_step 0x2049c1 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffeb)
      (mov_r64_imm32_effect_exact 0x2049c1 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffeb)
      h.pc b2049c1 rfl rfl
    have z : Changed r k root 0x2049c8 0 ((0xffffffffffffffeb#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2049c8 : Site where
  pc := 0x2049c8
  step := fun s => (s.go 0x2049ce).signal 4 (condHolds 4 (cmpSpec ((s.g 6).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049ce
      (cmp_r32_imm32_effect_step 0x2049c8 0xfe 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x2049c8 0xfe 0x4000 (by decide) (by decide))
      h.pc b2049c8 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i2049ce : Site where
  pc := 0x2049ce
  step := fun s => s.go (if s.bit then 0x20498f else 0x2049d0)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xbf s.bit (u.cond g (by decide)) b2049ce (by decide))

def i2049d0 : Site where
  pc := 0x2049d0
  step := fun s => s.set 0x2049d3 0 (((memLoad s.ram (s.g 5 + 0xfffffffffffffff0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xfffffffffffffff0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xf0)).addr (stage r k) 0x2049d3 = s.g 5 + 0xfffffffffffffff0 := by
      change reg (stage r k) 5 + 0xfffffffffffffff0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2049d3
      (mov_r32_m32_low_effect_step_data 0x2049d0 0 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2049d0 0 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2049d0 rfl rfl
    have z : Changed r k root 0x2049d3 0 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xf0)).addr (stage r k) 0x2049d3) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2049d3 : Site where
  pc := 0x2049d3
  step := fun s => s.set 0x2049da 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049da
      (imul_r64_r64_imm32_effect_step 0x2049d3 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x2049d3 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b2049d3 rfl rfl
    have z : Changed r k root 0x2049da 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2049da : Site where
  pc := 0x2049da
  step := fun s => s.set 0x2049e0 6 (((memLoad s.ram (s.g 0 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x2049e0 = s.g 0 + 0x222af4 := by
      change reg (stage r k) 0 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2049e0
      (mov_r32_m32_low_effect_step_data 0x2049da 6 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2049da 6 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2049da rfl rfl
    have z : Changed r k root 0x2049e0 6 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x2049e0) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2049e0 : Site where
  pc := 0x2049e0
  step := fun s => s.set 0x2049e6 0 (((memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x2049e6 = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2049e6
      (mov_r32_m32_low_effect_step_data 0x2049e0 0 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x2049e0 0 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2049e0 rfl rfl
    have z : Changed r k root 0x2049e6 0 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x2049e6) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i2049e6 : Site where
  pc := 0x2049e6
  step := fun s => s.set 0x2049e8 7 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049e8
      (mov_r32_r32_effect_step 0x2049e6 0xc7 (by decide))
      (mov_r32_r32_effect_exact 0x2049e6 0xc7 (by decide))
      h.pc b2049e6 rfl rfl
    have z : Changed r k root 0x2049e8 7 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2049e8 : Site where
  pc := 0x2049e8
  step := fun s => s.set 0x2049eb 7 ((((s.g 7).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049eb
      (shr_r32_imm8_effect_step 0x2049e8 0xef 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x2049e8 0xef 0x6 (by decide) (by decide))
      h.pc b2049e8 rfl rfl
    have z : Changed r k root 0x2049eb 7 ((((reg (stage r k) 7).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2049eb : Site where
  pc := 0x2049eb
  step := fun s => (s.go 0x2049f1).signal 4 (condHolds 4 (cmpSpec ((s.g 6).setWidth 32) (memLoad s.ram (s.g 3 + 0x2bc) 32)))
  guard := fun s _ => Readable s (s.g 3 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x2049f1 = s.g 3 + 0x2bc := by
      change reg (stage r k) 3 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x2049f1
      (cmp_r32_m32_effect_step_data 0x2049eb 6 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (cmp_r32_m32_effect_exact_data 0x2049eb 6 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b2049eb rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) (memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x2049f1) 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i2049f1 : Site where
  pc := 0x2049f1
  step := fun s => s.set 0x2049f4 7 ((if (!s.bit) then ((s.g 0).setWidth 32) else ((s.g 7).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049f4
      (cmov_r32_r32_effect_step 0x2049f1 5 0xf8 (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x2049f1 5 0xf8 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b2049f1 rfl rfl
    have z : Changed r k root 0x2049f4 7 ((if (!s.bit) then ((reg (stage r k) 0).setWidth 32) else ((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i2049f4 : Site where
  pc := 0x2049f4
  step := fun s => s.set 0x2049f6 7 ((~~~((s.g 7).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049f6
      (not_r32_effect_step 0x2049f4 0xd7 (by decide) (by decide))
      (not_r32_effect_exact 0x2049f4 0xd7 (by decide) (by decide))
      h.pc b2049f4 rfl rfl
    have z : Changed r k root 0x2049f6 7 ((~~~((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i2049f6 : Site where
  pc := 0x2049f6
  step := fun s => s.set 0x2049fd 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x2049fd
      (mov_r64_imm32_effect_step 0x2049f6 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x2049f6 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b2049f6 rfl rfl
    have z : Changed r k root 0x2049fd 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i2049fd : Site where
  pc := 0x2049fd
  step := fun s => (s.go 0x204a01).signal 4 (((((s.g 7).setWidth 8) &&& (0x3#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a01
      (test_r8_imm8_effect_step 0x2049fd 0x40 0xc7 0x3 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x2049fd 0x40 0xc7 0x3 (by decide) (by decide) (by decide))
      h.pc b2049fd rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 7).setWidth 8) &&& (0x3#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204a01 : Site where
  pc := 0x204a01
  step := fun s => s.go (if (!s.bit) then 0x20498f else 0x204a03)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x8c (!s.bit) (u.ne g) b204a01 (by decide))

def i204a03 : Site where
  pc := 0x204a03
  step := fun s => s.write 0x204a0d (s.g 2 + 0x222afc) (0x0#32)
  guard := fun s P => WritableBytes s (s.g 2 + 0x222afc) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222afc)).addr (stage r k) 0x204a0d = s.g 2 + 0x222afc := by
      change reg (stage r k) 2 + 0x222afc = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204a0d (0x0#32) wr
      (mov_m32_imm32_effect_step_data 0x204a03 (.base 2 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      (mov_m32_imm32_effect_exact_data 0x204a03 (.base 2 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204a03 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204a0d : Site where
  pc := 0x204a0d
  step := fun s => (s.go 0x204a10).signal 4 ((((s.g 1) &&& (s.g 1)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a10
      (test_r64_r64_effect_step 0x204a0d 0x48 0xc9 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204a0d 0x48 0xc9 (by decide) (by decide))
      h.pc b204a0d rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 1) &&& (reg (stage r k) 1)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204a10 : Site where
  pc := 0x204a10
  step := fun s => s.go (if s.bit then 0x204a9d else 0x204a16)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x87 s.bit (u.cond g (by decide)) b204a10 (by decide))

def i204a16 : Site where
  pc := 0x204a16
  step := fun s => s.set 0x204a1d 0 ((s.g 2 + 0x222ae0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a1d
      (lea_r64_effect_step 0x204a16 0x48 (by decide) 0 (.base 2 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204a16 0x48 (by decide) 0 (.base 2 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      h.pc b204a16 rfl rfl
    have z : Changed r k root 0x204a1d 0 ((reg (stage r k) 2 + 0x222ae0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204a1d : Site where
  pc := 0x204a1d
  step := fun s => (s.go 0x204a21).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x0) 64) (0x0#64)))
  guard := fun s _ => Readable s (s.g 0 + 0x0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 .none).addr (stage r k) 0x204a21 = s.g 0 + 0x0 := by
      change reg (stage r k) 0 + 0x0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204a21
      (cmp_m64_imm8_effect_step_data 0x204a1d 0x48 (by decide) (.base 0 .none) (by decide) (by decide) (by decide) 0x0)
      (cmp_m64_imm8_effect_exact_data 0x204a1d 0x48 (by decide) (.base 0 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204a1d rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 .none).addr (stage r k) 0x204a21) 64) (0x0#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204a21 : Site where
  pc := 0x204a21
  step := fun s => s.go (if s.bit then 0x204a9d else 0x204a23)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x7a s.bit (u.cond g (by decide)) b204a21 (by decide))

def i204a23 : Site where
  pc := 0x204a23
  step := fun s => (s.go 0x204a2a).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 2 + 0x222b00) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 2 + 0x222b00) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222b00)).addr (stage r k) 0x204a2a = s.g 2 + 0x222b00 := by
      change reg (stage r k) 2 + 0x222b00 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204a2a
      (cmp_m32_imm8_effect_step_data 0x204a23 (.base 2 (.d32 0x222b00)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204a23 (.base 2 (.d32 0x222b00)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204a23 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222b00)).addr (stage r k) 0x204a2a) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204a2a : Site where
  pc := 0x204a2a
  step := fun s => s.go (if (!s.bit) then 0x204a9d else 0x204a2c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x71 (!s.bit) (u.ne g) b204a2a (by decide))

def i204a2c : Site where
  pc := 0x204a2c
  step := fun s => s.set 0x204a33 6 ((s.g 2 + 0x222af0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a33
      (lea_r64_effect_step 0x204a2c 0x48 (by decide) 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204a2c 0x48 (by decide) 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      h.pc b204a2c rfl rfl
    have z : Changed r k root 0x204a33 6 ((reg (stage r k) 2 + 0x222af0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204a33 : Site where
  pc := 0x204a33
  step := fun s => s.set 0x204a35 7 ((((s.g 7).setWidth 32) ^^^ ((s.g 7).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a35
      (xor_r32_r32_effect_step 0x204a33 0xff (by decide))
      (xor_r32_r32_effect_exact 0x204a33 0xff (by decide))
      h.pc b204a33 rfl rfl
    have z : Changed r k root 0x204a35 7 ((((reg (stage r k) 7).setWidth 32) ^^^ ((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204a35 : Site where
  pc := 0x204a35
  step := fun s => s.go 0x204a43
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xc b204a35 (by decide))

def i204a37 : Site where
  pc := 0x204a37
  step := fun s => s.set 0x204a3a 7 ((s.g 7) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a3a
      (inc_r64_effect_step 0x204a37 0x48 0xc7 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x204a37 0x48 0xc7 (by decide) (by decide) (by decide))
      h.pc b204a37 rfl rfl
    have z : Changed r k root 0x204a3a 7 ((reg (stage r k) 7) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204a3a : Site where
  pc := 0x204a3a
  step := fun s => (s.go 0x204a41).signal 4 (condHolds 4 (cmpSpec (s.g 7) (0x800#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a41
      (cmp_r64_imm32_effect_step 0x204a3a 0x48 0xff 0x800 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x204a3a 0x48 0xff 0x800 (by decide) (by decide) (by decide))
      h.pc b204a3a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 7) (0x800#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204a41 : Site where
  pc := 0x204a41
  step := fun s => s.go (if s.bit then 0x204a7e else 0x204a43)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x3b s.bit (u.cond g (by decide)) b204a41 (by decide))

def i204a43 : Site where
  pc := 0x204a43
  step := fun s => s.set 0x204a4a 1 (((memLoad s.ram (s.g 2 + (s.g 7 <<< 2) + 0x222b48) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + (s.g 7 <<< 2) + 0x222b48) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 2 (some 7) 2 (.d32 0x222b48)).addr (stage r k) 0x204a4a = s.g 2 + (s.g 7 <<< 2) + 0x222b48 := by
      change reg (stage r k) 2 + (reg (stage r k) 7 <<< 2) + 0x222b48 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204a4a
      (mov_r32_m32_low_effect_step_data 0x204a43 1 (.sib 2 (some 7) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204a43 1 (.sib 2 (some 7) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204a43 rfl rfl
    have z : Changed r k root 0x204a4a 1 (((memLoad (stage r k).external ((AddrMode.sib 2 (some 7) 2 (.d32 0x222b48)).addr (stage r k) 0x204a4a) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204a4a : Site where
  pc := 0x204a4a
  step := fun s => (s.go 0x204a4c).signal 4 (((((s.g 1).setWidth 32) &&& ((s.g 1).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a4c
      (test_r32_r32_effect_step 0x204a4a 0xc9 (by decide))
      (test_r32_r32_effect_exact 0x204a4a 0xc9 (by decide))
      h.pc b204a4a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 32) &&& ((reg (stage r k) 1).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204a4c : Site where
  pc := 0x204a4c
  step := fun s => s.go (if s.bit then 0x204a37 else 0x204a4e)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xe9 s.bit (u.cond g (by decide)) b204a4c (by decide))

def i204a4e : Site where
  pc := 0x204a4e
  step := fun s => s.set 0x204a50 1 ((((s.g 1).setWidth 32) - 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a50
      (dec_r32_effect_step 0x204a4e 0xc9 (by decide) (by decide))
      (dec_r32_effect_exact 0x204a4e 0xc9 (by decide) (by decide))
      h.pc b204a4e rfl rfl
    have z : Changed r k root 0x204a50 1 ((((reg (stage r k) 1).setWidth 32) - 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204a50 : Site where
  pc := 0x204a50
  step := fun s => s.set 0x204a57 8 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a57
      (mov_r64_imm32_effect_step 0x204a50 0x49 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x204a50 0x49 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b204a50 rfl rfl
    have z : Changed r k root 0x204a57 8 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204a57 : Site where
  pc := 0x204a57
  step := fun s => s.set 0x204a5a 8 ((s.g 8).rotateLeft (shiftCount 64 ((s.g 1).setWidth 8)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a5a
      (rol_r64_cl_effect_step 0x204a57 0x49 0xc0 (by decide) (by decide) (by decide))
      (rol_r64_cl_effect_exact 0x204a57 0x49 0xc0 (by decide) (by decide) (by decide))
      h.pc b204a57 rfl rfl
    have z : Changed r k root 0x204a5a 8 ((reg (stage r k) 8).rotateLeft (shiftCount 64 ((reg (stage r k) 1).setWidth 8))) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204a5a : Site where
  pc := 0x204a5a
  step := fun s => s.set 0x204a5d 1 ((((s.g 1).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a5d
      (shr_r32_imm8_effect_step 0x204a5a 0xe9 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x204a5a 0xe9 0x6 (by decide) (by decide))
      h.pc b204a5a rfl rfl
    have z : Changed r k root 0x204a5d 1 ((((reg (stage r k) 1).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204a5d : Site where
  pc := 0x204a5d
  step := fun s => s.write 0x204a65 ((s.g 1 <<< 3) + 0x429300) ((memLoad s.ram ((s.g 1 <<< 3) + 0x429300) 64) &&& (s.g 8))
  guard := fun s P => WritableBytes s ((s.g 1 <<< 3) + 0x429300) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.abs (some 1) 3 0x429300).addr (stage r k) 0x204a65 = (s.g 1 <<< 3) + 0x429300 := by
      change (reg (stage r k) 1 <<< 3) + 0x429300 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204a65 (memLoad (stage r k).external ((AddrMode.abs (some 1) 3 0x429300).addr (stage r k) 0x204a65) 64 &&& (reg (stage r k) 8)) wr
      (and_m64_r64_effect_step_data 0x204a5d 0x4c (by decide) 0 (.abs (some 1) 3 0x429300) (by decide) (by decide) (by decide))
      (and_m64_r64_effect_exact_data 0x204a5d 0x4c (by decide) 0 (.abs (some 1) 3 0x429300) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root,wr.toBacked⟩ b204a5d (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp)
    rw [Backed.load (n := 64) wr.toBacked,stage_ram,addr] at st
    exact u.store g o h.covered st (by rw [u.load 64 g.readable,u.regs])

def i204a65 : Site where
  pc := 0x204a65
  step := fun s => s.write 0x204a70 (s.g 2 + (s.g 7 <<< 2) + 0x222b48) (0x0#32)
  guard := fun s P => WritableBytes s (s.g 2 + (s.g 7 <<< 2) + 0x222b48) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 2 (some 7) 2 (.d32 0x222b48)).addr (stage r k) 0x204a70 = s.g 2 + (s.g 7 <<< 2) + 0x222b48 := by
      change reg (stage r k) 2 + (reg (stage r k) 7 <<< 2) + 0x222b48 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204a70 (0x0#32) wr
      (mov_m32_imm32_effect_step_data 0x204a65 (.sib 2 (some 7) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide) 0x0)
      (mov_m32_imm32_effect_exact_data 0x204a65 (.sib 2 (some 7) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204a65 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204a70 : Site where
  pc := 0x204a70
  step := fun s => s.go 0x204a37
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xc5 b204a70 (by decide))

def i204a72 : Site where
  pc := 0x204a72
  step := fun s => s.set 0x204a79 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a79
      (mov_r64_imm32_effect_step 0x204a72 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x204a72 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b204a72 rfl rfl
    have z : Changed r k root 0x204a79 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204a79 : Site where
  pc := 0x204a79
  step := fun s => s.go 0x20498f
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xffffff11 b204a79 (by decide))

def i204a7e : Site where
  pc := 0x204a7e
  step := fun s => s.write 0x204a89 (s.g 2 + 0x222ae8) (0x0#64)
  guard := fun s P => WritableBytes s (s.g 2 + 0x222ae8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222ae8)).addr (stage r k) 0x204a89 = s.g 2 + 0x222ae8 := by
      change reg (stage r k) 2 + 0x222ae8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204a89 (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x204a7e 0x48 (by decide) (.base 2 (.d32 0x222ae8)) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x204a7e 0x48 (by decide) (.base 2 (.d32 0x222ae8)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204a7e (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204a89 : Site where
  pc := 0x204a89
  step := fun s => s.write 0x204a90 (s.g 0 + 0x0) (0x0#64)
  guard := fun s P => WritableBytes s (s.g 0 + 0x0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 .none).addr (stage r k) 0x204a90 = s.g 0 + 0x0 := by
      change reg (stage r k) 0 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204a90 (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x204a89 0x48 (by decide) (.base 0 .none) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x204a89 0x48 (by decide) (.base 0 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204a89 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204a90 : Site where
  pc := 0x204a90
  step := fun s => s.write 0x204a96 (s.g 6 + 0x0) (0x0#32)
  guard := fun s P => WritableBytes s (s.g 6 + 0x0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 .none).addr (stage r k) 0x204a96 = s.g 6 + 0x0 := by
      change reg (stage r k) 6 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204a96 (0x0#32) wr
      (mov_m32_imm32_effect_step_data 0x204a90 (.base 6 .none) (by decide) (by decide) (by decide) 0x0)
      (mov_m32_imm32_effect_exact_data 0x204a90 (.base 6 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204a90 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204a96 : Site where
  pc := 0x204a96
  step := fun s => s.write 0x204a9d (s.g 2 + 0x222b08) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 2 + 0x222b08) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222b08)).addr (stage r k) 0x204a9d = s.g 2 + 0x222b08 := by
      change reg (stage r k) 2 + 0x222b08 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204a9d (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x204a96 (.base 2 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x204a96 (.base 2 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204a96 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204a9d : Site where
  pc := 0x204a9d
  step := fun s => s.set 0x204a9f 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204a9f
      (xor_r32_r32_effect_step 0x204a9d 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x204a9d 0xc0 (by decide))
      h.pc b204a9d rfl rfl
    have z : Changed r k root 0x204a9f 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204a9f : Site where
  pc := 0x204a9f
  step := fun s => s.go 0x20498f
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffeeb b204a9f (by decide))

def i204ab0 : Site where
  pc := 0x204ab0
  step := fun s => (s.go 0x204ab7).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204ab7 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204ab7
      (cmp_m32_imm8_effect_step_data 0x204ab0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204ab0 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204ab0 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204ab7) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204ab7 : Site where
  pc := 0x204ab7
  step := fun s => s.go (if s.bit then 0x204b1b else 0x204ab9)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x62 s.bit (u.cond g (by decide)) b204ab7 (by decide))

def i204ab9 : Site where
  pc := 0x204ab9
  step := fun s => s.push 0x204aba (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204ab9) (u.regs _)

def i204aba : Site where
  pc := 0x204aba
  step := fun s => s.set 0x204abd 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204abd
      (mov_r64_r64_effect_step 0x204aba 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204aba 0x48 0xe5 (by decide) (by decide))
      h.pc b204aba rfl rfl
    have z : Changed r k root 0x204abd 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204abd : Site where
  pc := 0x204abd
  step := fun s => s.push 0x204abf (s.g 15)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x57 (by unfold PushOpcode; decide) b204abd) (u.regs _)

def i204abf : Site where
  pc := 0x204abf
  step := fun s => s.push 0x204ac1 (s.g 14)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x56 (by unfold PushOpcode; decide) b204abf) (u.regs _)

def i204ac1 : Site where
  pc := 0x204ac1
  step := fun s => s.push 0x204ac3 (s.g 12)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.pushHi o h (by rw [u.regs]) (u.cell g.cell) 0x54 (by unfold PushOpcode; decide) b204ac1) (u.regs _)

def i204ac3 : Site where
  pc := 0x204ac3
  step := fun s => s.push 0x204ac4 (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b204ac3) (u.regs _)

def i204ac4 : Site where
  pc := 0x204ac4
  step := fun s => s.set 0x204ac8 4 ((s.g 4) - (0x10#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ac8
      (sub_r64_imm8_effect_step 0x204ac4 0x48 0xec 0x10 (by decide) (by decide) (by decide))
      (sub_r64_imm8_effect_exact 0x204ac4 0x48 0xec 0x10 (by decide) (by decide) (by decide))
      h.pc b204ac4 rfl rfl
    have z : Changed r k root 0x204ac8 4 ((reg (stage r k) 4) - (0x10#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ac8 : Site where
  pc := 0x204ac8
  step := fun s => s.set 0x204acb 14 ((s.g 2))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204acb
      (mov_r64_r64_effect_step 0x204ac8 0x49 0xd6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204ac8 0x49 0xd6 (by decide) (by decide))
      h.pc b204ac8 rfl rfl
    have z : Changed r k root 0x204acb 14 ((reg (stage r k) 2)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204acb : Site where
  pc := 0x204acb
  step := fun s => s.set 0x204ace 3 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ace
      (mov_r64_r64_effect_step 0x204acb 0x48 0xfb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204acb 0x48 0xfb (by decide) (by decide))
      h.pc b204acb rfl rfl
    have z : Changed r k root 0x204ace 3 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ace : Site where
  pc := 0x204ace
  step := fun s => s.set 0x204ad2 1 ((s.g 5 + 0xffffffffffffffd0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ad2
      (lea_r64_effect_step 0x204ace 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204ace 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      h.pc b204ace rfl rfl
    have z : Changed r k root 0x204ad2 1 ((reg (stage r k) 5 + 0xffffffffffffffd0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ad2 : Site where
  pc := 0x204ad2
  step := fun s => s.set 0x204ad6 8 ((s.g 5 + 0xffffffffffffffd4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ad6
      (lea_r64_effect_step 0x204ad2 0x4c (by decide) 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204ad2 0x4c (by decide) 0 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      h.pc b204ad2 rfl rfl
    have z : Changed r k root 0x204ad6 8 ((reg (stage r k) 5 + 0xffffffffffffffd4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ad6 : Site where
  pc := 0x204ad6
  step := fun s => s.set 0x204adb 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204adb
      (mov_r32_imm32_effect_step 0x204ad6 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x204ad6 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b204ad6 rfl rfl
    have z : Changed r k root 0x204adb 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204adb : Site where
  pc := 0x204adb
  step := fun s => s.set 0x204ae1 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ae1
      (mov_r32_imm32_rex_effect_step 0x204adb 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x204adb 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b204adb rfl rfl
    have z : Changed r k root 0x204ae1 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204ae1 : Site where
  pc := 0x204ae1
  step := fun s => s.push 0x203f10 0x204ae6
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff42a b204ae1 (by decide)) rfl

def i204ae6 : Site where
  pc := 0x204ae6
  step := fun s => (s.go 0x204ae9).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ae9
      (test_r64_r64_effect_step 0x204ae6 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204ae6 0x48 0xc0 (by decide) (by decide))
      h.pc b204ae6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204ae9 : Site where
  pc := 0x204ae9
  step := fun s => s.go (if (!s.bit) then 0x204b0e else 0x204aeb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x23 (!s.bit) (u.ne g) b204ae9 (by decide))

def i204aeb : Site where
  pc := 0x204aeb
  step := fun s => s.set 0x204aef 1 ((s.g 5 + 0xffffffffffffffd8))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204aef
      (lea_r64_effect_step 0x204aeb 0x48 (by decide) 1 (.base 5 (.d8 0xd8)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204aeb 0x48 (by decide) 1 (.base 5 (.d8 0xd8)) (by decide) (by decide) (by decide))
      h.pc b204aeb rfl rfl
    have z : Changed r k root 0x204aef 1 ((reg (stage r k) 5 + 0xffffffffffffffd8)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204aef : Site where
  pc := 0x204aef
  step := fun s => s.set 0x204af3 8 ((s.g 5 + 0xffffffffffffffdc))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204af3
      (lea_r64_effect_step 0x204aef 0x4c (by decide) 0 (.base 5 (.d8 0xdc)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204aef 0x4c (by decide) 0 (.base 5 (.d8 0xdc)) (by decide) (by decide) (by decide))
      h.pc b204aef rfl rfl
    have z : Changed r k root 0x204af3 8 ((reg (stage r k) 5 + 0xffffffffffffffdc)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204af3 : Site where
  pc := 0x204af3
  step := fun s => s.set 0x204af8 2 (((0x629440#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204af8
      (mov_r32_imm32_effect_step 0x204af3 0xba (by unfold MovImmOpcode; decide) 0x629440)
      (mov_r32_imm32_effect_exact 0x204af3 0xba (by unfold MovImmOpcode; decide) 0x629440)
      h.pc b204af3 rfl rfl
    have z : Changed r k root 0x204af8 2 (((0x629440#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204af8 : Site where
  pc := 0x204af8
  step := fun s => s.set 0x204afe 9 (((0x629540#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204afe
      (mov_r32_imm32_rex_effect_step 0x204af8 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629540)
      (mov_r32_imm32_rex_effect_exact 0x204af8 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629540)
      h.pc b204af8 rfl rfl
    have z : Changed r k root 0x204afe 9 (((0x629540#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204afe : Site where
  pc := 0x204afe
  step := fun s => s.set 0x204b01 7 ((s.g 3))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b01
      (mov_r64_r64_effect_step 0x204afe 0x48 0xdf (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204afe 0x48 0xdf (by decide) (by decide))
      h.pc b204afe rfl rfl
    have z : Changed r k root 0x204b01 7 ((reg (stage r k) 3)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b01 : Site where
  pc := 0x204b01
  step := fun s => s.set 0x204b04 6 ((s.g 14))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b04
      (mov_r64_r64_effect_step 0x204b01 0x4c 0xf6 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204b01 0x4c 0xf6 (by decide) (by decide))
      h.pc b204b01 rfl rfl
    have z : Changed r k root 0x204b04 6 ((reg (stage r k) 14)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b04 : Site where
  pc := 0x204b04
  step := fun s => s.push 0x203f10 0x204b09
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff407 b204b04 (by decide)) rfl

def i204b09 : Site where
  pc := 0x204b09
  step := fun s => (s.go 0x204b0c).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b0c
      (test_r64_r64_effect_step 0x204b09 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204b09 0x48 0xc0 (by decide) (by decide))
      h.pc b204b09 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204b0c : Site where
  pc := 0x204b0c
  step := fun s => s.go (if s.bit then 0x204b23 else 0x204b0e)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x15 s.bit (u.cond g (by decide)) b204b0c (by decide))

def i204b0e : Site where
  pc := 0x204b0e
  step := fun s => s.set 0x204b12 4 ((s.g 4) + (0x10#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b12
      (add_r64_imm8_effect_step 0x204b0e 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x204b0e 0x48 0xc4 0x10 (by decide) (by decide) (by decide))
      h.pc b204b0e rfl rfl
    have z : Changed r k root 0x204b12 4 ((reg (stage r k) 4) + (0x10#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b12 : Site where
  pc := 0x204b12
  step := fun s => s.pop 0x204b13 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b204b12)

def i204b13 : Site where
  pc := 0x204b13
  step := fun s => s.pop 0x204b15 12
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5c (by unfold PopOpcode; decide) (by decide) b204b13)

def i204b15 : Site where
  pc := 0x204b15
  step := fun s => s.pop 0x204b17 14
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5e (by unfold PopOpcode; decide) (by decide) b204b15)

def i204b17 : Site where
  pc := 0x204b17
  step := fun s => s.pop 0x204b19 15
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.popHi o h (u.regs 4) (u.top g) 0x5f (by unfold PopOpcode; decide) (by decide) b204b17)

def i204b19 : Site where
  pc := 0x204b19
  step := fun s => s.pop 0x204b1a 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b204b19)

def i204b1a : Site where
  pc := 0x204b1a
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b204b1a) rfl

def i204b23 : Site where
  pc := 0x204b23
  step := fun s => s.set 0x204b26 1 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x204b26 = s.g 5 + 0xffffffffffffffd4 := by
      change reg (stage r k) 5 + 0xffffffffffffffd4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b26
      (mov_r32_m32_low_effect_step_data 0x204b23 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204b23 1 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204b23 rfl rfl
    have z : Changed r k root 0x204b26 1 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd4)).addr (stage r k) 0x204b26) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204b26 : Site where
  pc := 0x204b26
  step := fun s => s.set 0x204b2b 2 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b2b
      (mov_r32_imm32_effect_step 0x204b26 0xba (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x204b26 0xba (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b204b26 rfl rfl
    have z : Changed r k root 0x204b2b 2 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204b2b : Site where
  pc := 0x204b2b
  step := fun s => s.set 0x204b32 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b32
      (mov_r64_imm32_effect_step 0x204b2b 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x204b2b 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b204b2b rfl rfl
    have z : Changed r k root 0x204b32 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204b32 : Site where
  pc := 0x204b32
  step := fun s => (s.go 0x204b35).signal 4 (condHolds 4 (cmpSpec (s.g 1) (s.g 2)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b35
      (cmp_r64_r64_effect_step 0x204b32 0x48 0xd1 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x204b32 0x48 0xd1 (by decide) (by decide))
      h.pc b204b32 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (reg (stage r k) 2) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204b35 : Site where
  pc := 0x204b35
  step := fun s => s.go (if s.bit then 0x204b0e else 0x204b37)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xd7 s.bit (u.cond g (by decide)) b204b35 (by decide))

def i204b37 : Site where
  pc := 0x204b37
  step := fun s => (s.go 0x204b3a).signal 4 ((((s.g 1) &&& (s.g 1)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b3a
      (test_r64_r64_effect_step 0x204b37 0x48 0xc9 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204b37 0x48 0xc9 (by decide) (by decide))
      h.pc b204b37 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 1) &&& (reg (stage r k) 1)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204b3a : Site where
  pc := 0x204b3a
  step := fun s => s.go (if s.bit then 0x204bfb else 0x204b40)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xbb s.bit (u.cond g (by decide)) b204b3a (by decide))

def i204b40 : Site where
  pc := 0x204b40
  step := fun s => (s.go 0x204b47).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (0x629400) 8) (0x0#8)))
  guard := fun s _ => Readable s (0x629400) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x4248b9).addr (stage r k) 0x204b47 = 0x629400 := by
      change 0x629400 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b47
      (cmp_m8_imm8_effect_step_data 0x204b40 (.rip 0x4248b9) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_effect_exact_data 0x204b40 (.rip 0x4248b9) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204b40 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip 0x4248b9).addr (stage r k) 0x204b47) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204b47 : Site where
  pc := 0x204b47
  step := fun s => s.go (if s.bit then 0x204bfb else 0x204b4d)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xae s.bit (u.cond g (by decide)) b204b47 (by decide))

def i204b4d : Site where
  pc := 0x204b4d
  step := fun s => (s.go 0x204b54).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (0x629540) 8) (0x0#8)))
  guard := fun s _ => Readable s (0x629540) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.rip 0x4249ec).addr (stage r k) 0x204b54 = 0x629540 := by
      change 0x629540 = _
      exact rfl
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b54
      (cmp_m8_imm8_effect_step_data 0x204b4d (.rip 0x4249ec) (by decide) (by decide) (by decide) 0x0)
      (cmp_m8_imm8_effect_exact_data 0x204b4d (.rip 0x4249ec) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204b4d rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip 0x4249ec).addr (stage r k) 0x204b54) 8) (0x0#8) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204b54 : Site where
  pc := 0x204b54
  step := fun s => s.go (if s.bit then 0x204bfb else 0x204b5a)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xa1 s.bit (u.cond g (by decide)) b204b54 (by decide))

def i204b5a : Site where
  pc := 0x204b5a
  step := fun s => s.set 0x204b5d 0 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x204b5d = s.g 5 + 0xffffffffffffffd0 := by
      change reg (stage r k) 5 + 0xffffffffffffffd0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b5d
      (mov_r32_m32_low_effect_step_data 0x204b5a 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204b5a 0 (.base 5 (.d8 0xd0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204b5a rfl rfl
    have z : Changed r k root 0x204b5d 0 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd0)).addr (stage r k) 0x204b5d) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204b5d : Site where
  pc := 0x204b5d
  step := fun s => s.set 0x204b63 2 (((memLoad s.ram (s.g 3 + 0x2bc) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 3 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x204b63 = s.g 3 + 0x2bc := by
      change reg (stage r k) 3 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b63
      (mov_r32_m32_low_effect_step_data 0x204b5d 2 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204b5d 2 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204b5d rfl rfl
    have z : Changed r k root 0x204b63 2 (((memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x204b63) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204b63 : Site where
  pc := 0x204b63
  step := fun s => s.set 0x204b6a 0 (BitVec.ofInt 64 ((s.g 0).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b6a
      (imul_r64_r64_imm32_effect_step 0x204b63 0x48 (by decide) 0xc0 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204b63 0x48 (by decide) 0xc0 (by decide) 0x2068)
      h.pc b204b63 rfl rfl
    have z : Changed r k root 0x204b6a 0 (BitVec.ofInt 64 ((reg (stage r k) 0).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b6a : Site where
  pc := 0x204b6a
  step := fun s => s.set 0x204b70 6 (((memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204b70 = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b70
      (mov_r32_m32_low_effect_step_data 0x204b6a 6 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204b6a 6 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204b6a rfl rfl
    have z : Changed r k root 0x204b70 6 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204b70) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204b70 : Site where
  pc := 0x204b70
  step := fun s => s.set 0x204b72 7 ((((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b72
      (mov_r32_r32_effect_step 0x204b70 0xf7 (by decide))
      (mov_r32_r32_effect_exact 0x204b70 0xf7 (by decide))
      h.pc b204b70 rfl rfl
    have z : Changed r k root 0x204b72 7 ((((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b72 : Site where
  pc := 0x204b72
  step := fun s => s.set 0x204b75 7 ((((s.g 7).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b75
      (shr_r32_imm8_effect_step 0x204b72 0xef 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x204b72 0xef 0x6 (by decide) (by decide))
      h.pc b204b72 rfl rfl
    have z : Changed r k root 0x204b75 7 ((((reg (stage r k) 7).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b75 : Site where
  pc := 0x204b75
  step := fun s => (s.go 0x204b7b).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x222af4) 32) ((s.g 2).setWidth 32)))
  guard := fun s _ => Readable s (s.g 0 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x204b7b = s.g 0 + 0x222af4 := by
      change reg (stage r k) 0 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b7b
      (cmp_m32_r32_effect_step_data 0x204b75 2 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (cmp_m32_r32_effect_exact_data 0x204b75 2 (.base 0 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204b75 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af4)).addr (stage r k) 0x204b7b) 32) ((reg (stage r k) 2).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204b7b : Site where
  pc := 0x204b7b
  step := fun s => s.set 0x204b7e 7 ((if (!s.bit) then ((s.g 6).setWidth 32) else ((s.g 7).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b7e
      (cmov_r32_r32_effect_step 0x204b7b 5 0xfe (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x204b7b 5 0xfe (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b204b7b rfl rfl
    have z : Changed r k root 0x204b7e 7 ((if (!s.bit) then ((reg (stage r k) 6).setWidth 32) else ((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204b7e : Site where
  pc := 0x204b7e
  step := fun s => s.set 0x204b80 7 ((~~~((s.g 7).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b80
      (not_r32_effect_step 0x204b7e 0xd7 (by decide) (by decide))
      (not_r32_effect_exact 0x204b7e 0xd7 (by decide) (by decide))
      h.pc b204b7e rfl rfl
    have z : Changed r k root 0x204b80 7 ((~~~((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b80 : Site where
  pc := 0x204b80
  step := fun s => s.set 0x204b87 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b87
      (mov_r64_imm32_effect_step 0x204b80 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x204b80 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b204b80 rfl rfl
    have z : Changed r k root 0x204b87 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204b87 : Site where
  pc := 0x204b87
  step := fun s => (s.go 0x204b8b).signal 4 (((((s.g 7).setWidth 8) &&& (0x3#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b8b
      (test_r8_imm8_effect_step 0x204b87 0x40 0xc7 0x3 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x204b87 0x40 0xc7 0x3 (by decide) (by decide) (by decide))
      h.pc b204b87 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 7).setWidth 8) &&& (0x3#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204b8b : Site where
  pc := 0x204b8b
  step := fun s => s.go (if (!s.bit) then 0x204b0e else 0x204b8d)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x81 (!s.bit) (u.ne g) b204b8b (by decide))

def i204b8d : Site where
  pc := 0x204b8d
  step := fun s => s.set 0x204b91 14 (((memLoad s.ram (s.g 5 + 0xffffffffffffffd8) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffd8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xd8)).addr (stage r k) 0x204b91 = s.g 5 + 0xffffffffffffffd8 := by
      change reg (stage r k) 5 + 0xffffffffffffffd8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b91
      (mov_r32_m32_effect_step_data 0x204b8d 0x44 (by decide) 6 (.base 5 (.d8 0xd8)) (by decide) (by decide) (by decide))
      (mov_r32_m32_effect_exact_data 0x204b8d 0x44 (by decide) 6 (.base 5 (.d8 0xd8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204b8d rfl rfl
    have z : Changed r k root 0x204b91 14 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xd8)).addr (stage r k) 0x204b91) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204b91 : Site where
  pc := 0x204b91
  step := fun s => s.set 0x204b98 6 (BitVec.ofInt 64 ((s.g 14).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204b98
      (imul_r64_r64_imm32_effect_step 0x204b91 0x49 (by decide) 0xf6 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204b91 0x49 (by decide) 0xf6 (by decide) 0x2068)
      h.pc b204b91 rfl rfl
    have z : Changed r k root 0x204b98 6 (BitVec.ofInt 64 ((reg (stage r k) 14).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204b98 : Site where
  pc := 0x204b98
  step := fun s => s.set 0x204b9e 7 (((memLoad s.ram (s.g 6 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 6 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222af0)).addr (stage r k) 0x204b9e = s.g 6 + 0x222af0 := by
      change reg (stage r k) 6 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204b9e
      (mov_r32_m32_low_effect_step_data 0x204b98 7 (.base 6 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204b98 7 (.base 6 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204b98 rfl rfl
    have z : Changed r k root 0x204b9e 7 (((memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222af0)).addr (stage r k) 0x204b9e) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204b9e : Site where
  pc := 0x204b9e
  step := fun s => s.set 0x204ba1 8 ((((s.g 7).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ba1
      (mov_r32_r32_rex_effect_step 0x204b9e 0x41 0xf8 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x204b9e 0x41 0xf8 (by decide) (by decide))
      h.pc b204b9e rfl rfl
    have z : Changed r k root 0x204ba1 8 ((((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ba1 : Site where
  pc := 0x204ba1
  step := fun s => s.set 0x204ba5 8 ((((s.g 8).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ba5
      (shr_r32_imm8_rex_effect_step 0x204ba1 0x41 0xe8 0x6 (by decide) (by decide) (by decide))
      (shr_r32_imm8_rex_effect_exact 0x204ba1 0x41 0xe8 0x6 (by decide) (by decide) (by decide))
      h.pc b204ba1 rfl rfl
    have z : Changed r k root 0x204ba5 8 ((((reg (stage r k) 8).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ba5 : Site where
  pc := 0x204ba5
  step := fun s => (s.go 0x204bab).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 6 + 0x222af4) 32) ((s.g 2).setWidth 32)))
  guard := fun s _ => Readable s (s.g 6 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222af4)).addr (stage r k) 0x204bab = s.g 6 + 0x222af4 := by
      change reg (stage r k) 6 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204bab
      (cmp_m32_r32_effect_step_data 0x204ba5 2 (.base 6 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (cmp_m32_r32_effect_exact_data 0x204ba5 2 (.base 6 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204ba5 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222af4)).addr (stage r k) 0x204bab) 32) ((reg (stage r k) 2).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204bab : Site where
  pc := 0x204bab
  step := fun s => s.set 0x204baf 8 ((if (!s.bit) then ((s.g 7).setWidth 32) else ((s.g 8).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204baf
      (cmov_r32_r32_rex_effect_step 0x204bab 5 0x44 (by decide) 0xc7 (by decide) (!s.bit))
      (cmov_r32_r32_rex_effect_exact 0x204bab 5 0x44 (by decide) 0xc7 (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b204bab rfl rfl
    have z : Changed r k root 0x204baf 8 ((if (!s.bit) then ((reg (stage r k) 7).setWidth 32) else ((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204baf : Site where
  pc := 0x204baf
  step := fun s => s.set 0x204bb2 8 ((~~~((s.g 8).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204bb2
      (not_r32_rex_effect_step 0x204baf 0x41 0xd0 (by decide) (by decide) (by decide))
      (not_r32_rex_effect_exact 0x204baf 0x41 0xd0 (by decide) (by decide) (by decide))
      h.pc b204baf rfl rfl
    have z : Changed r k root 0x204bb2 8 ((~~~((reg (stage r k) 8).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204bb2 : Site where
  pc := 0x204bb2
  step := fun s => (s.go 0x204bb6).signal 4 (((((s.g 8).setWidth 8) &&& (0x3#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204bb6
      (test_r8_imm8_effect_step 0x204bb2 0x41 0xc0 0x3 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x204bb2 0x41 0xc0 0x3 (by decide) (by decide) (by decide))
      h.pc b204bb2 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 8).setWidth 8) &&& (0x3#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204bb6 : Site where
  pc := 0x204bb6
  step := fun s => s.go (if (!s.bit) then 0x204b0e else 0x204bbc)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xffffff52 (!s.bit) (u.ne g) b204bb6 (by decide))

def i204bbc : Site where
  pc := 0x204bbc
  step := fun s => (s.go 0x204bc3).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 6 + 0x222afc) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 6 + 0x222afc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222afc)).addr (stage r k) 0x204bc3 = s.g 6 + 0x222afc := by
      change reg (stage r k) 6 + 0x222afc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204bc3
      (cmp_m32_imm8_effect_step_data 0x204bbc (.base 6 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204bbc (.base 6 (.d32 0x222afc)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204bbc rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222afc)).addr (stage r k) 0x204bc3) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204bc3 : Site where
  pc := 0x204bc3
  step := fun s => (s.set 0x204bca 0 ((0xfffffffffffffffe#64))).signal s.test s.bit
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204bca
      (mov_r64_imm32_effect_step 0x204bc3 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x204bc3 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b204bc3 rfl rfl
    have z : Changed r k root 0x204bca 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    refine carry u (u.change z (rfl)) ?_
    rw [(Fetched.result edge o).next o]
    exact e.agrees.agree .flags (by simp) rfl

def i204bca : Site where
  pc := 0x204bca
  step := fun s => s.go (if s.bit then 0x204b0e else 0x204bd0)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xffffff3e s.bit (u.cond g (by decide)) b204bca (by decide))

def i204bd0 : Site where
  pc := 0x204bd0
  step := fun s => s.set 0x204bd3 3 (((memLoad s.ram (s.g 5 + 0xffffffffffffffdc) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xffffffffffffffdc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xdc)).addr (stage r k) 0x204bd3 = s.g 5 + 0xffffffffffffffdc := by
      change reg (stage r k) 5 + 0xffffffffffffffdc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204bd3
      (mov_r32_m32_low_effect_step_data 0x204bd0 3 (.base 5 (.d8 0xdc)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204bd0 3 (.base 5 (.d8 0xdc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204bd0 rfl rfl
    have z : Changed r k root 0x204bd3 3 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xdc)).addr (stage r k) 0x204bd3) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204bd3 : Site where
  pc := 0x204bd3
  step := fun s => (s.go 0x204bd5).signal 4 (condHolds 4 (cmpSpec ((s.g 1).setWidth 32) ((s.g 3).setWidth 32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204bd5
      (cmp_r32_r32_effect_step 0x204bd3 0xd9 (by decide))
      (cmp_r32_r32_effect_exact 0x204bd3 0xd9 (by decide))
      h.pc b204bd3 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) ((reg (stage r k) 3).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204bd5 : Site where
  pc := 0x204bd5
  step := fun s => s.go (if s.bit then 0x204d0c else 0x204bdb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x131 s.bit (u.cond g (by decide)) b204bd5 (by decide))

def i204bdb : Site where
  pc := 0x204bdb
  step := fun s => s.set 0x204be2 15 (BitVec.ofInt 64 ((s.g 1).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204be2
      (imul_r64_r64_imm32_effect_step 0x204bdb 0x4c (by decide) 0xf9 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204bdb 0x4c (by decide) 0xf9 (by decide) 0x2068)
      h.pc b204bdb rfl rfl
    have z : Changed r k root 0x204be2 15 (BitVec.ofInt 64 ((reg (stage r k) 1).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204be2 : Site where
  pc := 0x204be2
  step := fun s => s.set 0x204be7 2 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204be7
      (mov_r32_imm32_effect_step 0x204be2 0xba (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204be2 0xba (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204be2 rfl rfl
    have z : Changed r k root 0x204be7 2 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204be7 : Site where
  pc := 0x204be7
  step := fun s => s.set 0x204bee 2 ((((s.g 2).setWidth 32) &&& (memLoad s.ram (s.g 15 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 15 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 15 (.d32 0x222af0)).addr (stage r k) 0x204bee = s.g 15 + 0x222af0 := by
      change reg (stage r k) 15 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204bee
      (and_r32_m32_rex_effect_step_data 0x204be7 0x41 (by decide) 2 (.base 15 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_rex_effect_exact_data 0x204be7 0x41 (by decide) 2 (.base 15 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204be7 rfl rfl
    have z : Changed r k root 0x204bee 2 ((((reg (stage r k) 2).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 15 (.d32 0x222af0)).addr (stage r k) 0x204bee) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204bee : Site where
  pc := 0x204bee
  step := fun s => (s.go 0x204bf4).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204bf4
      (cmp_r32_imm32_effect_step 0x204bee 0xfa 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204bee 0xfa 0x4000 (by decide) (by decide))
      h.pc b204bee rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204bf4 : Site where
  pc := 0x204bf4
  step := fun s => s.go (if (!s.bit) then 0x204c2e else 0x204bf6)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x38 (!s.bit) (u.ne g) b204bf4 (by decide))

def i204bf6 : Site where
  pc := 0x204bf6
  step := fun s => (s.go 0x204bf9).signal 4 (condHolds 4 (cmpSpec ((s.g 14).setWidth 32) ((s.g 1).setWidth 32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204bf9
      (cmp_r32_r32_rex_effect_step 0x204bf6 0x41 0xce (by decide) (by decide))
      (cmp_r32_r32_rex_effect_exact 0x204bf6 0x41 0xce (by decide) (by decide))
      h.pc b204bf6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 14).setWidth 32) ((reg (stage r k) 1).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204bf9 : Site where
  pc := 0x204bf9
  step := fun s => s.go (if (!s.bit) then 0x204c07 else 0x204bfb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xc (!s.bit) (u.ne g) b204bf9 (by decide))

def i204bfb : Site where
  pc := 0x204bfb
  step := fun s => s.set 0x204c02 0 ((0xffffffffffffffea#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c02
      (mov_r64_imm32_effect_step 0x204bfb 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      (mov_r64_imm32_effect_exact 0x204bfb 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffea)
      h.pc b204bfb rfl rfl
    have z : Changed r k root 0x204c02 0 ((0xffffffffffffffea#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204c02 : Site where
  pc := 0x204c02
  step := fun s => s.go 0x204b0e
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xffffff07 b204c02 (by decide))

def i204c07 : Site where
  pc := 0x204c07
  step := fun s => s.set 0x204c09 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c09
      (xor_r32_r32_effect_step 0x204c07 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x204c07 0xc0 (by decide))
      h.pc b204c07 rfl rfl
    have z : Changed r k root 0x204c09 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c09 : Site where
  pc := 0x204c09
  step := fun s => s.set 0x204c0c 6 ((((s.g 14).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c0c
      (mov_r32_r32_rex_effect_step 0x204c09 0x44 0xf6 (by decide) (by decide))
      (mov_r32_r32_rex_effect_exact 0x204c09 0x44 0xf6 (by decide) (by decide))
      h.pc b204c09 rfl rfl
    have z : Changed r k root 0x204c0c 6 ((((reg (stage r k) 14).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c0c : Site where
  pc := 0x204c0c
  step := fun s => (s.go 0x204c0e).signal 4 (((((s.g 6).setWidth 32) &&& ((s.g 6).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c0e
      (test_r32_r32_effect_step 0x204c0c 0xf6 (by decide))
      (test_r32_r32_effect_exact 0x204c0c 0xf6 (by decide))
      h.pc b204c0c rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 6).setWidth 32) &&& ((reg (stage r k) 6).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204c0e : Site where
  pc := 0x204c0e
  step := fun s => s.go (if s.bit then 0x204c2e else 0x204c10)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x1e s.bit (u.cond g (by decide)) b204c0e (by decide))

def i204c10 : Site where
  pc := 0x204c10
  step := fun s => (s.go 0x204c15).signal 7 (condHolds 7 (cmpSpec ((s.g 0).setWidth 32) (0xfe#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c15
      (cmp_eax_imm32_effect_step 0x204c10 0xfe)
      (cmp_eax_imm32_effect_exact 0x204c10 0xfe)
      h.pc b204c10 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0xfe#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 7 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204c15 : Site where
  pc := 0x204c15
  step := fun s => s.go (if s.bit then 0x204bfb else 0x204c17)
  guard := fun s _ => s.test = 7
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 7 0xe4 s.bit (u.cond g (by decide)) b204c15 (by decide))

def i204c17 : Site where
  pc := 0x204c17
  step := fun s => s.set 0x204c19 6 ((((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c19
      (mov_r32_r32_effect_step 0x204c17 0xf6 (by decide))
      (mov_r32_r32_effect_exact 0x204c17 0xf6 (by decide))
      h.pc b204c17 rfl rfl
    have z : Changed r k root 0x204c19 6 ((((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c19 : Site where
  pc := 0x204c19
  step := fun s => s.set 0x204c20 6 (BitVec.ofInt 64 ((s.g 6).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c20
      (imul_r64_r64_imm32_effect_step 0x204c19 0x48 (by decide) 0xf6 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204c19 0x48 (by decide) 0xf6 (by decide) 0x2068)
      h.pc b204c19 rfl rfl
    have z : Changed r k root 0x204c20 6 (BitVec.ofInt 64 ((reg (stage r k) 6).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c20 : Site where
  pc := 0x204c20
  step := fun s => s.set 0x204c26 6 (((memLoad s.ram (s.g 6 + 0x222af8) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 6 + 0x222af8) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 6 (.d32 0x222af8)).addr (stage r k) 0x204c26 = s.g 6 + 0x222af8 := by
      change reg (stage r k) 6 + 0x222af8 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204c26
      (mov_r32_m32_low_effect_step_data 0x204c20 6 (.base 6 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204c20 6 (.base 6 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204c20 rfl rfl
    have z : Changed r k root 0x204c26 6 (((memLoad (stage r k).external ((AddrMode.base 6 (.d32 0x222af8)).addr (stage r k) 0x204c26) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204c26 : Site where
  pc := 0x204c26
  step := fun s => s.set 0x204c28 0 ((((s.g 0).setWidth 32) + 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c28
      (inc_r32_effect_step 0x204c26 0xc0 (by decide) (by decide))
      (inc_r32_effect_exact 0x204c26 0xc0 (by decide) (by decide))
      h.pc b204c26 rfl rfl
    have z : Changed r k root 0x204c28 0 ((((reg (stage r k) 0).setWidth 32) + 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c28 : Site where
  pc := 0x204c28
  step := fun s => (s.go 0x204c2a).signal 4 (condHolds 4 (cmpSpec ((s.g 6).setWidth 32) ((s.g 1).setWidth 32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c2a
      (cmp_r32_r32_effect_step 0x204c28 0xce (by decide))
      (cmp_r32_r32_effect_exact 0x204c28 0xce (by decide))
      h.pc b204c28 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) ((reg (stage r k) 1).setWidth 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204c2a : Site where
  pc := 0x204c2a
  step := fun s => s.go (if (!s.bit) then 0x204c0c else 0x204c2c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xe0 (!s.bit) (u.ne g) b204c2a (by decide))

def i204c2c : Site where
  pc := 0x204c2c
  step := fun s => s.go 0x204bfb
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xcd b204c2c (by decide))

def i204c2e : Site where
  pc := 0x204c2e
  step := fun s => (s.go 0x204c31).signal 4 (condHolds 4 (cmpSpec ((s.g 3).setWidth 32) (0xffffffff#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c31
      (cmp_r32_imm8_effect_step 0x204c2e 0xfb 0xff (by decide) (by decide))
      (cmp_r32_imm8_effect_exact 0x204c2e 0xfb 0xff (by decide) (by decide))
      h.pc b204c2e rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 3).setWidth 32) (0xffffffff#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204c31 : Site where
  pc := 0x204c31
  step := fun s => s.go (if s.bit then 0x204cd7 else 0x204c37)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xa0 s.bit (u.cond g (by decide)) b204c31 (by decide))

def i204c37 : Site where
  pc := 0x204c37
  step := fun s => (s.go 0x204c3d).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c3d
      (cmp_r32_imm32_effect_step 0x204c37 0xfa 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204c37 0xfa 0x4000 (by decide) (by decide))
      h.pc b204c37 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204c3d : Site where
  pc := 0x204c3d
  step := fun s => s.go (if (!s.bit) then 0x204c6c else 0x204c3f)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x2d (!s.bit) (u.ne g) b204c3d (by decide))

def i204c3f : Site where
  pc := 0x204c3f
  step := fun s => s.set 0x204c46 0 (BitVec.ofInt 64 ((s.g 3).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c46
      (imul_r64_r64_imm32_effect_step 0x204c3f 0x48 (by decide) 0xc3 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204c3f 0x48 (by decide) 0xc3 (by decide) 0x2068)
      h.pc b204c3f rfl rfl
    have z : Changed r k root 0x204c46 0 (BitVec.ofInt 64 ((reg (stage r k) 3).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c46 : Site where
  pc := 0x204c46
  step := fun s => s.set 0x204c4b 1 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c4b
      (mov_r32_imm32_effect_step 0x204c46 0xb9 (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204c46 0xb9 (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204c46 rfl rfl
    have z : Changed r k root 0x204c4b 1 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204c4b : Site where
  pc := 0x204c4b
  step := fun s => s.set 0x204c51 1 ((((s.g 1).setWidth 32) &&& (memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204c51 = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204c51
      (and_r32_m32_effect_step_data 0x204c4b 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x204c4b 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204c4b rfl rfl
    have z : Changed r k root 0x204c51 1 ((((reg (stage r k) 1).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204c51) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204c51 : Site where
  pc := 0x204c51
  step := fun s => s.set 0x204c58 0 ((0xffffffffffffffec#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c58
      (mov_r64_imm32_effect_step 0x204c51 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      (mov_r64_imm32_effect_exact 0x204c51 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      h.pc b204c51 rfl rfl
    have z : Changed r k root 0x204c58 0 ((0xffffffffffffffec#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204c58 : Site where
  pc := 0x204c58
  step := fun s => (s.go 0x204c5e).signal 4 (condHolds 4 (cmpSpec ((s.g 1).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c5e
      (cmp_r32_imm32_effect_step 0x204c58 0xf9 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204c58 0xf9 0x4000 (by decide) (by decide))
      h.pc b204c58 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204c5e : Site where
  pc := 0x204c5e
  step := fun s => s.go (if (!s.bit) then 0x204b0e else 0x204c64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xfffffeaa (!s.bit) (u.ne g) b204c5e (by decide))

def i204c64 : Site where
  pc := 0x204c64
  step := fun s => (s.go 0x204c6a).signal 4 (condHolds 4 (cmpSpec ((s.g 2).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c6a
      (cmp_r32_imm32_effect_step 0x204c64 0xfa 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204c64 0xfa 0x4000 (by decide) (by decide))
      h.pc b204c64 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 2).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204c6a : Site where
  pc := 0x204c6a
  step := fun s => s.go (if s.bit then 0x204c91 else 0x204c6c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x25 s.bit (u.cond g (by decide)) b204c6a (by decide))

def i204c6c : Site where
  pc := 0x204c6c
  step := fun s => s.set 0x204c73 0 (BitVec.ofInt 64 ((s.g 3).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c73
      (imul_r64_r64_imm32_effect_step 0x204c6c 0x48 (by decide) 0xc3 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204c6c 0x48 (by decide) 0xc3 (by decide) 0x2068)
      h.pc b204c6c rfl rfl
    have z : Changed r k root 0x204c73 0 (BitVec.ofInt 64 ((reg (stage r k) 3).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c73 : Site where
  pc := 0x204c73
  step := fun s => s.set 0x204c78 1 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c78
      (mov_r32_imm32_effect_step 0x204c73 0xb9 (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204c73 0xb9 (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204c73 rfl rfl
    have z : Changed r k root 0x204c78 1 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204c78 : Site where
  pc := 0x204c78
  step := fun s => s.set 0x204c7e 1 ((((s.g 1).setWidth 32) &&& (memLoad s.ram (s.g 0 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204c7e = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204c7e
      (and_r32_m32_effect_step_data 0x204c78 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x204c78 1 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204c78 rfl rfl
    have z : Changed r k root 0x204c7e 1 ((((reg (stage r k) 1).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204c7e) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204c7e : Site where
  pc := 0x204c7e
  step := fun s => s.set 0x204c85 0 ((0xffffffffffffffeb#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c85
      (mov_r64_imm32_effect_step 0x204c7e 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffeb)
      (mov_r64_imm32_effect_exact 0x204c7e 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffeb)
      h.pc b204c7e rfl rfl
    have z : Changed r k root 0x204c85 0 ((0xffffffffffffffeb#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204c85 : Site where
  pc := 0x204c85
  step := fun s => (s.go 0x204c8b).signal 4 (condHolds 4 (cmpSpec ((s.g 1).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c8b
      (cmp_r32_imm32_effect_step 0x204c85 0xf9 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204c85 0xf9 0x4000 (by decide) (by decide))
      h.pc b204c85 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 1).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204c8b : Site where
  pc := 0x204c8b
  step := fun s => s.go (if s.bit then 0x204b0e else 0x204c91)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xfffffe7d s.bit (u.cond g (by decide)) b204c8b (by decide))

def i204c91 : Site where
  pc := 0x204c91
  step := fun s => s.set 0x204c98 12 (BitVec.ofInt 64 ((s.g 3).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c98
      (imul_r64_r64_imm32_effect_step 0x204c91 0x4c (by decide) 0xe3 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204c91 0x4c (by decide) 0xe3 (by decide) 0x2068)
      h.pc b204c91 rfl rfl
    have z : Changed r k root 0x204c98 12 (BitVec.ofInt 64 ((reg (stage r k) 3).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 12,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204c98 : Site where
  pc := 0x204c98
  step := fun s => s.set 0x204c9d 0 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204c9d
      (mov_r32_imm32_effect_step 0x204c98 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204c98 0xb8 (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204c98 rfl rfl
    have z : Changed r k root 0x204c9d 0 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204c9d : Site where
  pc := 0x204c9d
  step := fun s => s.set 0x204ca5 0 ((((s.g 0).setWidth 32) &&& (memLoad s.ram (s.g 12 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 12 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 none 0 (.d32 0x222af0)).addr (stage r k) 0x204ca5 = s.g 12 + 0x222af0 := by
      change reg (stage r k) 12 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204ca5
      (and_r32_m32_rex_effect_step_data 0x204c9d 0x41 (by decide) 0 (.sib 12 none 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_rex_effect_exact_data 0x204c9d 0x41 (by decide) 0 (.sib 12 none 0 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204c9d rfl rfl
    have z : Changed r k root 0x204ca5 0 ((((reg (stage r k) 0).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.sib 12 none 0 (.d32 0x222af0)).addr (stage r k) 0x204ca5) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204ca5 : Site where
  pc := 0x204ca5
  step := fun s => (s.go 0x204caa).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204caa
      (cmp_eax_imm32_effect_step 0x204ca5 0x4000)
      (cmp_eax_imm32_effect_exact 0x204ca5 0x4000)
      h.pc b204ca5 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204caa : Site where
  pc := 0x204caa
  step := fun s => s.go (if (!s.bit) then 0x204cc4 else 0x204cac)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x18 (!s.bit) (u.ne g) b204caa (by decide))

def i204cac : Site where
  pc := 0x204cac
  step := fun s => s.set 0x204cae 7 ((((s.g 3).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204cae
      (mov_r32_r32_effect_step 0x204cac 0xdf (by decide))
      (mov_r32_r32_effect_exact 0x204cac 0xdf (by decide))
      h.pc b204cac rfl rfl
    have z : Changed r k root 0x204cae 7 ((((reg (stage r k) 3).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204cae : Site where
  pc := 0x204cae
  step := fun s => s.push 0x204900 0x204cb3
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffffc4d b204cae (by decide)) rfl

def i204cb3 : Site where
  pc := 0x204cb3
  step := fun s => s.set 0x204cb5 1 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204cb5
      (mov_r32_r32_effect_step 0x204cb3 0xc1 (by decide))
      (mov_r32_r32_effect_exact 0x204cb3 0xc1 (by decide))
      h.pc b204cb3 rfl rfl
    have z : Changed r k root 0x204cb5 1 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204cb5 : Site where
  pc := 0x204cb5
  step := fun s => s.set 0x204cbc 0 ((0xffffffffffffffd9#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204cbc
      (mov_r64_imm32_effect_step 0x204cb5 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffd9)
      (mov_r64_imm32_effect_exact 0x204cb5 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffd9)
      h.pc b204cb5 rfl rfl
    have z : Changed r k root 0x204cbc 0 ((0xffffffffffffffd9#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204cbc : Site where
  pc := 0x204cbc
  step := fun s => (s.go 0x204cbe).signal 4 (((((s.g 1).setWidth 32) &&& ((s.g 1).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204cbe
      (test_r32_r32_effect_step 0x204cbc 0xc9 (by decide))
      (test_r32_r32_effect_exact 0x204cbc 0xc9 (by decide))
      h.pc b204cbc rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 32) &&& ((reg (stage r k) 1).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204cbe : Site where
  pc := 0x204cbe
  step := fun s => s.go (if (!s.bit) then 0x204b0e else 0x204cc4)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 5 0xfffffe4a (!s.bit) (u.ne g) b204cbe (by decide))

def i204cc4 : Site where
  pc := 0x204cc4
  step := fun s => s.write 0x204cd0 (s.g 12 + 0x222af8) (0x0#64)
  guard := fun s P => WritableBytes s (s.g 12 + 0x222af8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 12 none 0 (.d32 0x222af8)).addr (stage r k) 0x204cd0 = s.g 12 + 0x222af8 := by
      change reg (stage r k) 12 + 0x222af8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204cd0 (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x204cc4 0x49 (by decide) (.sib 12 none 0 (.d32 0x222af8)) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x204cc4 0x49 (by decide) (.sib 12 none 0 (.d32 0x222af8)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204cc4 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204cd0 : Site where
  pc := 0x204cd0
  step := fun s => s.set 0x204cd2 7 ((((s.g 3).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204cd2
      (mov_r32_r32_effect_step 0x204cd0 0xdf (by decide))
      (mov_r32_r32_effect_exact 0x204cd0 0xdf (by decide))
      h.pc b204cd0 rfl rfl
    have z : Changed r k root 0x204cd2 7 ((((reg (stage r k) 3).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204cd2 : Site where
  pc := 0x204cd2
  step := fun s => s.push 0x2032e0 0x204cd7
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xffffe609 b204cd2 (by decide)) rfl

def i204cd7 : Site where
  pc := 0x204cd7
  step := fun s => s.write 0x204cde (s.g 15 + 0x222af8) ((s.g 14).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 15 + 0x222af8) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 15 (.d32 0x222af8)).addr (stage r k) 0x204cde = s.g 15 + 0x222af8 := by
      change reg (stage r k) 15 + 0x222af8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204cde ((reg (stage r k) 14).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x204cd7 0x45 (by decide) 6 (.base 15 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      (mov_m32_r32_effect_exact_data 0x204cd7 0x45 (by decide) 6 (.base 15 (.d32 0x222af8)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204cd7 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204cde : Site where
  pc := 0x204cde
  step := fun s => s.set 0x204ce0 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ce0
      (xor_r32_r32_effect_step 0x204cde 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x204cde 0xc0 (by decide))
      h.pc b204cde rfl rfl
    have z : Changed r k root 0x204ce0 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204ce0 : Site where
  pc := 0x204ce0
  step := fun s => s.set 0x204ce7 1 (((memLoad s.ram (s.g 0 + 0x629540) 8).setWidth 32).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x629540) 1
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x629540)).addr (stage r k) 0x204ce7 = s.g 0 + 0x629540 := by
      change reg (stage r k) 0 + 0x629540 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204ce7
      (movzx_r32_m8_effect_step_data 0x204ce0 1 (.base 0 (.d32 0x629540)) (by decide) (by decide) (by decide))
      (movzx_r32_m8_effect_exact_data 0x204ce0 1 (.base 0 (.d32 0x629540)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204ce0 rfl rfl
    have z : Changed r k root 0x204ce7 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x629540)).addr (stage r k) 0x204ce7) 8).setWidth 32).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 8) rd,stage_ram,addr,u.load 8 g])

def i204ce7 : Site where
  pc := 0x204ce7
  step := fun s => (s.go 0x204ce9).signal 4 (((((s.g 1).setWidth 8) &&& ((s.g 1).setWidth 8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204ce9
      (test_r8_r8_effect_step 0x204ce7 0xc9 (by decide) (by decide) (by decide))
      (test_r8_r8_effect_exact 0x204ce7 0xc9 (by decide) (by decide) (by decide))
      h.pc b204ce7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 8) &&& ((reg (stage r k) 1).setWidth 8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204ce9 : Site where
  pc := 0x204ce9
  step := fun s => s.go (if s.bit then 0x204d01 else 0x204ceb)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x16 s.bit (u.cond g (by decide)) b204ce9 (by decide))

def i204ceb : Site where
  pc := 0x204ceb
  step := fun s => s.write 0x204cf3 (s.g 15 + (s.g 0 <<< 0) + 0x222b08) ((s.g 1).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 15 + (s.g 0 <<< 0) + 0x222b08) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 15 (some 0) 0 (.d32 0x222b08)).addr (stage r k) 0x204cf3 = s.g 15 + (s.g 0 <<< 0) + 0x222b08 := by
      change reg (stage r k) 15 + (reg (stage r k) 0 <<< 0) + 0x222b08 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204cf3 ((reg (stage r k) 1).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x204ceb 0x41 (by decide) 1 (.sib 15 (some 0) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x204ceb 0x41 (by decide) 1 (.sib 15 (some 0) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204ceb (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204cf3 : Site where
  pc := 0x204cf3
  step := fun s => s.set 0x204cf6 0 ((s.g 0) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204cf6
      (inc_r64_effect_step 0x204cf3 0x48 0xc0 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x204cf3 0x48 0xc0 (by decide) (by decide) (by decide))
      h.pc b204cf3 rfl rfl
    have z : Changed r k root 0x204cf6 0 ((reg (stage r k) 0) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204cf6 : Site where
  pc := 0x204cf6
  step := fun s => (s.go 0x204cfa).signal 4 (condHolds 4 (cmpSpec (s.g 0) (0x3c#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204cfa
      (cmp_r64_imm8_effect_step 0x204cf6 0x48 0xf8 0x3c (by decide) (by decide) (by decide))
      (cmp_r64_imm8_effect_exact 0x204cf6 0x48 0xf8 0x3c (by decide) (by decide) (by decide))
      h.pc b204cf6 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 0) (0x3c#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204cfa : Site where
  pc := 0x204cfa
  step := fun s => s.go (if (!s.bit) then 0x204ce0 else 0x204cfc)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xe4 (!s.bit) (u.ne g) b204cfa (by decide))

def i204cfc : Site where
  pc := 0x204cfc
  step := fun s => s.set 0x204d01 0 (((0x3c#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d01
      (mov_r32_imm32_effect_step 0x204cfc 0xb8 (by unfold MovImmOpcode; decide) 0x3c)
      (mov_r32_imm32_effect_exact 0x204cfc 0xb8 (by unfold MovImmOpcode; decide) 0x3c)
      h.pc b204cfc rfl rfl
    have z : Changed r k root 0x204d01 0 (((0x3c#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204d01 : Site where
  pc := 0x204d01
  step := fun s => s.set 0x204d03 0 ((((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d03
      (mov_r32_r32_effect_step 0x204d01 0xc0 (by decide))
      (mov_r32_r32_effect_exact 0x204d01 0xc0 (by decide))
      h.pc b204d01 rfl rfl
    have z : Changed r k root 0x204d03 0 ((((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d03 : Site where
  pc := 0x204d03
  step := fun s => s.write 0x204d0c (s.g 15 + (s.g 0 <<< 0) + 0x222b08) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 15 + (s.g 0 <<< 0) + 0x222b08) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 15 (some 0) 0 (.d32 0x222b08)).addr (stage r k) 0x204d0c = s.g 15 + (s.g 0 <<< 0) + 0x222b08 := by
      change reg (stage r k) 15 + (reg (stage r k) 0 <<< 0) + 0x222b08 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204d0c (0x0#8) wr
      (mov_m8_imm8_rex_effect_step_data 0x204d03 0x41 (by decide) (.sib 15 (some 0) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_rex_effect_exact_data 0x204d03 0x41 (by decide) (.sib 15 (some 0) 0 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204d03 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8RexEffect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204d0c : Site where
  pc := 0x204d0c
  step := fun s => s.set 0x204d0e 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d0e
      (xor_r32_r32_effect_step 0x204d0c 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x204d0c 0xc0 (by decide))
      h.pc b204d0c rfl rfl
    have z : Changed r k root 0x204d0e 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d0e : Site where
  pc := 0x204d0e
  step := fun s => s.go 0x204b0e
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffdfb b204d0e (by decide))

def i204d20 : Site where
  pc := 0x204d20
  step := fun s => (s.go 0x204d27).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 7 + 0x2c4) 32) (0x0#32)))
  guard := fun s _ => Readable s (s.g 7 + 0x2c4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204d27 = s.g 7 + 0x2c4 := by
      change reg (stage r k) 7 + 0x2c4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204d27
      (cmp_m32_imm8_effect_step_data 0x204d20 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      (cmp_m32_imm8_effect_exact_data 0x204d20 (.base 7 (.d32 0x2c4)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204d20 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 7 (.d32 0x2c4)).addr (stage r k) 0x204d27) 32) (0x0#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204d27 : Site where
  pc := 0x204d27
  step := fun s => s.go (if s.bit then 0x204d56 else 0x204d29)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x2d s.bit (u.cond g (by decide)) b204d27 (by decide))

def i204d29 : Site where
  pc := 0x204d29
  step := fun s => s.push 0x204d2a (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b204d29) (u.regs _)

def i204d2a : Site where
  pc := 0x204d2a
  step := fun s => s.set 0x204d2d 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d2d
      (mov_r64_r64_effect_step 0x204d2a 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204d2a 0x48 0xe5 (by decide) (by decide))
      h.pc b204d2a rfl rfl
    have z : Changed r k root 0x204d2d 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d2d : Site where
  pc := 0x204d2d
  step := fun s => s.push 0x204d2e (s.g 3)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x53 (by unfold PushOpcode; decide) b204d2d) (u.regs _)

def i204d2e : Site where
  pc := 0x204d2e
  step := fun s => s.push 0x204d2f (s.g 0)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x50 (by unfold PushOpcode; decide) b204d2e) (u.regs _)

def i204d2f : Site where
  pc := 0x204d2f
  step := fun s => s.set 0x204d32 3 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d32
      (mov_r64_r64_effect_step 0x204d2f 0x48 0xfb (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x204d2f 0x48 0xfb (by decide) (by decide))
      h.pc b204d2f rfl rfl
    have z : Changed r k root 0x204d32 3 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d32 : Site where
  pc := 0x204d32
  step := fun s => s.set 0x204d36 1 ((s.g 5 + 0xfffffffffffffff0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d36
      (lea_r64_effect_step 0x204d32 0x48 (by decide) 1 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204d32 0x48 (by decide) 1 (.base 5 (.d8 0xf0)) (by decide) (by decide) (by decide))
      h.pc b204d32 rfl rfl
    have z : Changed r k root 0x204d36 1 ((reg (stage r k) 5 + 0xfffffffffffffff0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d36 : Site where
  pc := 0x204d36
  step := fun s => s.set 0x204d3a 8 ((s.g 5 + 0xfffffffffffffff4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d3a
      (lea_r64_effect_step 0x204d36 0x4c (by decide) 0 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204d36 0x4c (by decide) 0 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      h.pc b204d36 rfl rfl
    have z : Changed r k root 0x204d3a 8 ((reg (stage r k) 5 + 0xfffffffffffffff4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d3a : Site where
  pc := 0x204d3a
  step := fun s => s.set 0x204d3f 2 (((0x629300#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d3f
      (mov_r32_imm32_effect_step 0x204d3a 0xba (by unfold MovImmOpcode; decide) 0x629300)
      (mov_r32_imm32_effect_exact 0x204d3a 0xba (by unfold MovImmOpcode; decide) 0x629300)
      h.pc b204d3a rfl rfl
    have z : Changed r k root 0x204d3f 2 (((0x629300#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204d3f : Site where
  pc := 0x204d3f
  step := fun s => s.set 0x204d45 9 (((0x629400#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d45
      (mov_r32_imm32_rex_effect_step 0x204d3f 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      (mov_r32_imm32_rex_effect_exact 0x204d3f 0x41 0xb9 (by decide) (by unfold MovImmOpcode; decide) 0x629400)
      h.pc b204d3f rfl rfl
    have z : Changed r k root 0x204d45 9 (((0x629400#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 9,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204d45 : Site where
  pc := 0x204d45
  step := fun s => s.push 0x203f10 0x204d4a
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (call o h (by rw [u.regs]) (u.cell g.cell) 0xfffff1c6 b204d45 (by decide)) rfl

def i204d4a : Site where
  pc := 0x204d4a
  step := fun s => (s.go 0x204d4d).signal 4 ((((s.g 0) &&& (s.g 0)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d4d
      (test_r64_r64_effect_step 0x204d4a 0x48 0xc0 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204d4a 0x48 0xc0 (by decide) (by decide))
      h.pc b204d4a rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 0) &&& (reg (stage r k) 0)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204d4d : Site where
  pc := 0x204d4d
  step := fun s => s.go (if s.bit then 0x204d5e else 0x204d4f)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xf s.bit (u.cond g (by decide)) b204d4d (by decide))

def i204d4f : Site where
  pc := 0x204d4f
  step := fun s => s.set 0x204d53 4 ((s.g 4) + (0x8#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d53
      (add_r64_imm8_effect_step 0x204d4f 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
      (add_r64_imm8_effect_exact 0x204d4f 0x48 0xc4 0x8 (by decide) (by decide) (by decide))
      h.pc b204d4f rfl rfl
    have z : Changed r k root 0x204d53 4 ((reg (stage r k) 4) + (0x8#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d53 : Site where
  pc := 0x204d53
  step := fun s => s.pop 0x204d54 3
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5b (by unfold PopOpcode; decide) (by decide) b204d53)

def i204d54 : Site where
  pc := 0x204d54
  step := fun s => s.pop 0x204d55 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b204d54)

def i204d55 : Site where
  pc := 0x204d55
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b204d55) rfl

def i204d5e : Site where
  pc := 0x204d5e
  step := fun s => s.set 0x204d61 1 (((memLoad s.ram (s.g 5 + 0xfffffffffffffff4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 5 + 0xfffffffffffffff4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 5 (.d8 0xf4)).addr (stage r k) 0x204d61 = s.g 5 + 0xfffffffffffffff4 := by
      change reg (stage r k) 5 + 0xfffffffffffffff4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204d61
      (mov_r32_m32_low_effect_step_data 0x204d5e 1 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204d5e 1 (.base 5 (.d8 0xf4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204d5e rfl rfl
    have z : Changed r k root 0x204d61 1 (((memLoad (stage r k).external ((AddrMode.base 5 (.d8 0xf4)).addr (stage r k) 0x204d61) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204d61 : Site where
  pc := 0x204d61
  step := fun s => s.set 0x204d66 0 (((0xffffffff#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d66
      (mov_r32_imm32_effect_step 0x204d61 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      (mov_r32_imm32_effect_exact 0x204d61 0xb8 (by unfold MovImmOpcode; decide) 0xffffffff)
      h.pc b204d61 rfl rfl
    have z : Changed r k root 0x204d66 0 (((0xffffffff#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204d66 : Site where
  pc := 0x204d66
  step := fun s => (s.go 0x204d69).signal 4 (condHolds 4 (cmpSpec (s.g 1) (s.g 0)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d69
      (cmp_r64_r64_effect_step 0x204d66 0x48 0xc1 (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x204d66 0x48 0xc1 (by decide) (by decide))
      h.pc b204d66 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 1) (reg (stage r k) 0) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i204d69 : Site where
  pc := 0x204d69
  step := fun s => s.go (if s.bit then 0x204e3b else 0x204d6f)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0xcc s.bit (u.cond g (by decide)) b204d69 (by decide))

def i204d6f : Site where
  pc := 0x204d6f
  step := fun s => s.set 0x204d76 2 (BitVec.ofInt 64 ((s.g 1).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d76
      (imul_r64_r64_imm32_effect_step 0x204d6f 0x48 (by decide) 0xd1 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204d6f 0x48 (by decide) 0xd1 (by decide) 0x2068)
      h.pc b204d6f rfl rfl
    have z : Changed r k root 0x204d76 2 (BitVec.ofInt 64 ((reg (stage r k) 1).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d76 : Site where
  pc := 0x204d76
  step := fun s => s.set 0x204d7b 6 (((0xf000#32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d7b
      (mov_r32_imm32_effect_step 0x204d76 0xbe (by unfold MovImmOpcode; decide) 0xf000)
      (mov_r32_imm32_effect_exact 0x204d76 0xbe (by unfold MovImmOpcode; decide) 0xf000)
      h.pc b204d76 rfl rfl
    have z : Changed r k root 0x204d7b 6 (((0xf000#32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204d7b : Site where
  pc := 0x204d7b
  step := fun s => s.set 0x204d81 6 ((((s.g 6).setWidth 32) &&& (memLoad s.ram (s.g 2 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x204d81 = s.g 2 + 0x222af0 := by
      change reg (stage r k) 2 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204d81
      (and_r32_m32_effect_step_data 0x204d7b 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (and_r32_m32_effect_exact_data 0x204d7b 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204d7b rfl rfl
    have z : Changed r k root 0x204d81 6 ((((reg (stage r k) 6).setWidth 32) &&& (memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x204d81) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204d81 : Site where
  pc := 0x204d81
  step := fun s => s.set 0x204d88 0 ((0xffffffffffffffec#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d88
      (mov_r64_imm32_effect_step 0x204d81 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      (mov_r64_imm32_effect_exact 0x204d81 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffec)
      h.pc b204d81 rfl rfl
    have z : Changed r k root 0x204d88 0 ((0xffffffffffffffec#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204d88 : Site where
  pc := 0x204d88
  step := fun s => (s.go 0x204d8e).signal 4 (condHolds 4 (cmpSpec ((s.g 6).setWidth 32) (0x4000#32)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d8e
      (cmp_r32_imm32_effect_step 0x204d88 0xfe 0x4000 (by decide) (by decide))
      (cmp_r32_imm32_effect_exact 0x204d88 0xfe 0x4000 (by decide) (by decide))
      h.pc b204d88 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 6).setWidth 32) (0x4000#32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204d8e : Site where
  pc := 0x204d8e
  step := fun s => s.go (if (!s.bit) then 0x204d4f else 0x204d90)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xbf (!s.bit) (u.ne g) b204d8e (by decide))

def i204d90 : Site where
  pc := 0x204d90
  step := fun s => s.set 0x204d96 0 (((memLoad s.ram (s.g 2 + 0x222af4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + 0x222af4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222af4)).addr (stage r k) 0x204d96 = s.g 2 + 0x222af4 := by
      change reg (stage r k) 2 + 0x222af4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204d96
      (mov_r32_m32_low_effect_step_data 0x204d90 0 (.base 2 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204d90 0 (.base 2 (.d32 0x222af4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204d90 rfl rfl
    have z : Changed r k root 0x204d96 0 (((memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222af4)).addr (stage r k) 0x204d96) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204d96 : Site where
  pc := 0x204d96
  step := fun s => s.set 0x204d9c 6 (((memLoad s.ram (s.g 2 + 0x222af0) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 2 + 0x222af0) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x204d9c = s.g 2 + 0x222af0 := by
      change reg (stage r k) 2 + 0x222af0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204d9c
      (mov_r32_m32_low_effect_step_data 0x204d96 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204d96 6 (.base 2 (.d32 0x222af0)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204d96 rfl rfl
    have z : Changed r k root 0x204d9c 6 (((memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222af0)).addr (stage r k) 0x204d9c) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204d9c : Site where
  pc := 0x204d9c
  step := fun s => s.set 0x204d9e 7 ((((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204d9e
      (mov_r32_r32_effect_step 0x204d9c 0xf7 (by decide))
      (mov_r32_r32_effect_exact 0x204d9c 0xf7 (by decide))
      h.pc b204d9c rfl rfl
    have z : Changed r k root 0x204d9e 7 ((((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204d9e : Site where
  pc := 0x204d9e
  step := fun s => s.set 0x204da1 7 ((((s.g 7).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204da1
      (shr_r32_imm8_effect_step 0x204d9e 0xef 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x204d9e 0xef 0x6 (by decide) (by decide))
      h.pc b204d9e rfl rfl
    have z : Changed r k root 0x204da1 7 ((((reg (stage r k) 7).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204da1 : Site where
  pc := 0x204da1
  step := fun s => (s.go 0x204da7).signal 4 (condHolds 4 (cmpSpec ((s.g 0).setWidth 32) (memLoad s.ram (s.g 3 + 0x2bc) 32)))
  guard := fun s _ => Readable s (s.g 3 + 0x2bc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x204da7 = s.g 3 + 0x2bc := by
      change reg (stage r k) 3 + 0x2bc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204da7
      (cmp_r32_m32_effect_step_data 0x204da1 0 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      (cmp_r32_m32_effect_exact_data 0x204da1 0 (.base 3 (.d32 0x2bc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204da1 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec ((reg (stage r k) 0).setWidth 32) (memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x2bc)).addr (stage r k) 0x204da7) 32) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204da7 : Site where
  pc := 0x204da7
  step := fun s => s.set 0x204daa 7 ((if (!s.bit) then ((s.g 6).setWidth 32) else ((s.g 7).setWidth 32)).setWidth 64)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204daa
      (cmov_r32_r32_effect_step 0x204da7 5 0xfe (by decide) (!s.bit))
      (cmov_r32_r32_effect_exact 0x204da7 5 0xfe (by decide) (!s.bit))
      ⟨h.pc,(u.ne g)⟩ b204da7 rfl rfl
    have z : Changed r k root 0x204daa 7 ((if (!s.bit) then ((reg (stage r k) 6).setWidth 32) else ((reg (stage r k) 7).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204daa : Site where
  pc := 0x204daa
  step := fun s => s.set 0x204db1 0 ((0xfffffffffffffff3#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204db1
      (mov_r64_imm32_effect_step 0x204daa 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      (mov_r64_imm32_effect_exact 0x204daa 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffff3)
      h.pc b204daa rfl rfl
    have z : Changed r k root 0x204db1 0 ((0xfffffffffffffff3#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204db1 : Site where
  pc := 0x204db1
  step := fun s => (s.go 0x204db5).signal 4 (((((s.g 7).setWidth 8) &&& (0x1#8)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204db5
      (test_r8_imm8_effect_step 0x204db1 0x40 0xc7 0x1 (by decide) (by decide) (by decide))
      (test_r8_imm8_effect_exact 0x204db1 0x40 0xc7 0x1 (by decide) (by decide) (by decide))
      h.pc b204db1 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 7).setWidth 8) &&& (0x1#8)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204db5 : Site where
  pc := 0x204db5
  step := fun s => s.go (if s.bit then 0x204d4f else 0x204db7)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x98 s.bit (u.cond g (by decide)) b204db5 (by decide))

def i204db7 : Site where
  pc := 0x204db7
  step := fun s => s.set 0x204dbd 6 (((memLoad s.ram (s.g 3 + 0x2d4) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 3 + 0x2d4) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2d4)).addr (stage r k) 0x204dbd = s.g 3 + 0x2d4 := by
      change reg (stage r k) 3 + 0x2d4 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204dbd
      (mov_r32_m32_low_effect_step_data 0x204db7 6 (.base 3 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204db7 6 (.base 3 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204db7 rfl rfl
    have z : Changed r k root 0x204dbd 6 (((memLoad (stage r k).external ((AddrMode.base 3 (.d32 0x2d4)).addr (stage r k) 0x204dbd) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204dbd : Site where
  pc := 0x204dbd
  step := fun s => s.write 0x204dc3 (s.g 2 + 0x222b00) ((memLoad s.ram (s.g 2 + 0x222b00) 32) + 1)
  guard := fun s P => WritableBytes s (s.g 2 + 0x222b00) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 (.d32 0x222b00)).addr (stage r k) 0x204dc3 = s.g 2 + 0x222b00 := by
      change reg (stage r k) 2 + 0x222b00 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204dc3 (memLoad (stage r k).external ((AddrMode.base 2 (.d32 0x222b00)).addr (stage r k) 0x204dc3) 32 + 1) wr
      (inc_m32_effect_step_data 0x204dbd (.base 2 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      (inc_m32_effect_exact_data 0x204dbd (.base 2 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root,wr.toBacked⟩ b204dbd (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp)
    rw [Backed.load (n := 32) wr.toBacked,stage_ram,addr] at st
    exact u.store g o h.covered st (by rw [u.load 32 g.readable])

def i204dc3 : Site where
  pc := 0x204dc3
  step := fun s => s.write 0x204dc9 (s.g 3 + 0x2d4) ((s.g 1).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 3 + 0x2d4) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 3 (.d32 0x2d4)).addr (stage r k) 0x204dc9 = s.g 3 + 0x2d4 := by
      change reg (stage r k) 3 + 0x2d4 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204dc9 ((reg (stage r k) 1).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x204dc3 1 (.base 3 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x204dc3 1 (.base 3 (.d32 0x2d4)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204dc3 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204dc9 : Site where
  pc := 0x204dc9
  step := fun s => s.set 0x204dd0 0 (BitVec.ofInt 64 ((s.g 6).toInt * (0x2068#64).toInt))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204dd0
      (imul_r64_r64_imm32_effect_step 0x204dc9 0x48 (by decide) 0xc6 (by decide) 0x2068)
      (imul_r64_r64_imm32_effect_exact 0x204dc9 0x48 (by decide) 0xc6 (by decide) 0x2068)
      h.pc b204dc9 rfl rfl
    have z : Changed r k root 0x204dd0 0 (BitVec.ofInt 64 ((reg (stage r k) 6).toInt * (0x2068#64).toInt)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204dd0 : Site where
  pc := 0x204dd0
  step := fun s => s.set 0x204dd6 1 (((memLoad s.ram (s.g 0 + 0x222b00) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + 0x222b00) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222b00)).addr (stage r k) 0x204dd6 = s.g 0 + 0x222b00 := by
      change reg (stage r k) 0 + 0x222b00 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204dd6
      (mov_r32_m32_low_effect_step_data 0x204dd0 1 (.base 0 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204dd0 1 (.base 0 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204dd0 rfl rfl
    have z : Changed r k root 0x204dd6 1 (((memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222b00)).addr (stage r k) 0x204dd6) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204dd6 : Site where
  pc := 0x204dd6
  step := fun s => s.set 0x204dd8 1 ((((s.g 1).setWidth 32) - 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204dd8
      (dec_r32_effect_step 0x204dd6 0xc9 (by decide) (by decide))
      (dec_r32_effect_exact 0x204dd6 0xc9 (by decide) (by decide))
      h.pc b204dd6 rfl rfl
    have z : Changed r k root 0x204dd8 1 ((((reg (stage r k) 1).setWidth 32) - 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204dd8 : Site where
  pc := 0x204dd8
  step := fun s => s.write 0x204dde (s.g 0 + 0x222b00) ((s.g 1).setWidth 32)
  guard := fun s P => WritableBytes s (s.g 0 + 0x222b00) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222b00)).addr (stage r k) 0x204dde = s.g 0 + 0x222b00 := by
      change reg (stage r k) 0 + 0x222b00 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204dde ((reg (stage r k) 1).setWidth 32) wr
      (mov_m32_r32_low_effect_step_data 0x204dd8 1 (.base 0 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      (mov_m32_r32_low_effect_exact_data 0x204dd8 1 (.base 0 (.d32 0x222b00)) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b204dd8 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32R32LowEffect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i204dde : Site where
  pc := 0x204dde
  step := fun s => (s.go 0x204de1).signal 4 ((((s.g 6) &&& (s.g 6)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204de1
      (test_r64_r64_effect_step 0x204dde 0x48 0xf6 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x204dde 0x48 0xf6 (by decide) (by decide))
      h.pc b204dde rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 6) &&& (reg (stage r k) 6)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204de1 : Site where
  pc := 0x204de1
  step := fun s => s.go (if s.bit then 0x204e6a else 0x204de7)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond32 o h 4 0x83 s.bit (u.cond g (by decide)) b204de1 (by decide))

def i204de7 : Site where
  pc := 0x204de7
  step := fun s => s.set 0x204dee 2 ((s.g 0 + 0x222ae0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204dee
      (lea_r64_effect_step 0x204de7 0x48 (by decide) 2 (.base 0 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      (lea_r64_effect_exact 0x204de7 0x48 (by decide) 2 (.base 0 (.d32 0x222ae0)) (by decide) (by decide) (by decide))
      h.pc b204de7 rfl rfl
    have z : Changed r k root 0x204dee 2 ((reg (stage r k) 0 + 0x222ae0)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204dee : Site where
  pc := 0x204dee
  step := fun s => (s.go 0x204df2).signal 4 (condHolds 4 (cmpSpec (memLoad s.ram (s.g 2 + 0x0) 64) (0x0#64)))
  guard := fun s _ => Readable s (s.g 2 + 0x0) 8
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 .none).addr (stage r k) 0x204df2 = s.g 2 + 0x0 := by
      change reg (stage r k) 2 + 0x0 = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204df2
      (cmp_m64_imm8_effect_step_data 0x204dee 0x48 (by decide) (.base 2 .none) (by decide) (by decide) (by decide) 0x0)
      (cmp_m64_imm8_effect_exact_data 0x204dee 0x48 (by decide) (.base 2 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,rd.limit,rd⟩ b204dee rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.base 2 .none).addr (stage r k) 0x204df2) 64) (0x0#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [Backed.load (n := 64) rd,stage_ram,addr,u.load 64 g])

def i204df2 : Site where
  pc := 0x204df2
  step := fun s => s.go (if s.bit then 0x204e6a else 0x204df4)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x76 s.bit (u.cond g (by decide)) b204df2 (by decide))

def i204df4 : Site where
  pc := 0x204df4
  step := fun s => (s.set 0x204dfa 1 ((((s.g 1).setWidth 32) ||| (memLoad s.ram (s.g 0 + 0x222afc) 32)).setWidth 64)).signal 4 ((((s.g 1).setWidth 32) ||| (memLoad s.ram (s.g 0 + 0x222afc) 32) == 0))
  guard := fun s _ => Readable s (s.g 0 + 0x222afc) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222afc)).addr (stage r k) 0x204dfa = s.g 0 + 0x222afc := by
      change reg (stage r k) 0 + 0x222afc = _
      exact (by rw [u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204dfa
      (or_r32_m32_effect_step_data 0x204df4 1 (.base 0 (.d32 0x222afc)) (by decide) (by decide) (by decide))
      (or_r32_m32_effect_exact_data 0x204df4 1 (.base 0 (.d32 0x222afc)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204df4 rfl rfl
    have z : Changed r k root 0x204dfa 1 ((((reg (stage r k) 1).setWidth 32) ||| (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222afc)).addr (stage r k) 0x204dfa) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    refine signal (u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])) ?_
    rw [cc,(Fetched.result edge o).next o]
    have f : (flags t).ZF = (((reg (stage r k) 1).setWidth 32) ||| (memLoad (stage r k).external ((AddrMode.base 0 (.d32 0x222afc)).addr (stage r k) 0x204dfa) 32) == 0) := e.flags.2.2.2.1
    change (flags t).ZF = _
    rw [f]
    exact (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g,u.regs])

def i204dfa : Site where
  pc := 0x204dfa
  step := fun s => s.go (if (!s.bit) then 0x204e6a else 0x204dfc)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0x6e (!s.bit) (u.ne g) b204dfa (by decide))

def i204dfc : Site where
  pc := 0x204dfc
  step := fun s => s.set 0x204dfe 6 ((((s.g 6).setWidth 32) ^^^ ((s.g 6).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204dfe
      (xor_r32_r32_effect_step 0x204dfc 0xf6 (by decide))
      (xor_r32_r32_effect_exact 0x204dfc 0xf6 (by decide))
      h.pc b204dfc rfl rfl
    have z : Changed r k root 0x204dfe 6 ((((reg (stage r k) 6).setWidth 32) ^^^ ((reg (stage r k) 6).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204dfe : Site where
  pc := 0x204dfe
  step := fun s => s.go 0x204e0c
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xc b204dfe (by decide))

def i204e00 : Site where
  pc := 0x204e00
  step := fun s => s.set 0x204e03 6 ((s.g 6) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e03
      (inc_r64_effect_step 0x204e00 0x48 0xc6 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x204e00 0x48 0xc6 (by decide) (by decide) (by decide))
      h.pc b204e00 rfl rfl
    have z : Changed r k root 0x204e03 6 ((reg (stage r k) 6) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204e03 : Site where
  pc := 0x204e03
  step := fun s => (s.go 0x204e0a).signal 4 (condHolds 4 (cmpSpec (s.g 6) (0x800#64)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e0a
      (cmp_r64_imm32_effect_step 0x204e03 0x48 0xfe 0x800 (by decide) (by decide) (by decide))
      (cmp_r64_imm32_effect_exact 0x204e03 0x48 0xfe 0x800 (by decide) (by decide) (by decide))
      h.pc b204e03 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 6) (0x800#64) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs])

def i204e0a : Site where
  pc := 0x204e0a
  step := fun s => s.go (if s.bit then 0x204e47 else 0x204e0c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x3b s.bit (u.cond g (by decide)) b204e0a (by decide))

def i204e0c : Site where
  pc := 0x204e0c
  step := fun s => s.set 0x204e13 1 (((memLoad s.ram (s.g 0 + (s.g 6 <<< 2) + 0x222b48) 32)).setWidth 64)
  guard := fun s _ => Readable s (s.g 0 + (s.g 6 <<< 2) + 0x222b48) 4
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 0 (some 6) 2 (.d32 0x222b48)).addr (stage r k) 0x204e13 = s.g 0 + (s.g 6 <<< 2) + 0x222b48 := by
      change reg (stage r k) 0 + (reg (stage r k) 6 <<< 2) + 0x222b48 = _
      exact (by rw [u.regs,u.regs])
    have rd := (u.backed g).busData
    rw [←addr] at rd
    obtain ⟨t,edge,e⟩ := plain h 0x204e13
      (mov_r32_m32_low_effect_step_data 0x204e0c 1 (.sib 0 (some 6) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide))
      (mov_r32_m32_low_effect_exact_data 0x204e0c 1 (.sib 0 (some 6) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide))
      ⟨h.pc,rd.limit,rd⟩ b204e0c rfl rfl
    have z : Changed r k root 0x204e13 1 (((memLoad (stage r k).external ((AddrMode.sib 0 (some 6) 2 (.d32 0x222b48)).addr (stage r k) 0x204e13) 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [Backed.load (n := 32) rd,stage_ram,addr,u.load 32 g])

def i204e13 : Site where
  pc := 0x204e13
  step := fun s => (s.go 0x204e15).signal 4 (((((s.g 1).setWidth 32) &&& ((s.g 1).setWidth 32)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e15
      (test_r32_r32_effect_step 0x204e13 0xc9 (by decide))
      (test_r32_r32_effect_exact 0x204e13 0xc9 (by decide))
      h.pc b204e13 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = ((((reg (stage r k) 1).setWidth 32) &&& ((reg (stage r k) 1).setWidth 32)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i204e15 : Site where
  pc := 0x204e15
  step := fun s => s.go (if s.bit then 0x204e00 else 0x204e17)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0xe9 s.bit (u.cond g (by decide)) b204e15 (by decide))

def i204e17 : Site where
  pc := 0x204e17
  step := fun s => s.set 0x204e19 1 ((((s.g 1).setWidth 32) - 1).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e19
      (dec_r32_effect_step 0x204e17 0xc9 (by decide) (by decide))
      (dec_r32_effect_exact 0x204e17 0xc9 (by decide) (by decide))
      h.pc b204e17 rfl rfl
    have z : Changed r k root 0x204e19 1 ((((reg (stage r k) 1).setWidth 32) - 1).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204e19 : Site where
  pc := 0x204e19
  step := fun s => s.set 0x204e20 7 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e20
      (mov_r64_imm32_effect_step 0x204e19 0x48 0xc7 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x204e19 0x48 0xc7 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b204e19 rfl rfl
    have z : Changed r k root 0x204e20 7 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204e20 : Site where
  pc := 0x204e20
  step := fun s => s.set 0x204e23 7 ((s.g 7).rotateLeft (shiftCount 64 ((s.g 1).setWidth 8)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e23
      (rol_r64_cl_effect_step 0x204e20 0x48 0xc7 (by decide) (by decide) (by decide))
      (rol_r64_cl_effect_exact 0x204e20 0x48 0xc7 (by decide) (by decide) (by decide))
      h.pc b204e20 rfl rfl
    have z : Changed r k root 0x204e23 7 ((reg (stage r k) 7).rotateLeft (shiftCount 64 ((reg (stage r k) 1).setWidth 8))) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs,u.regs])

def i204e23 : Site where
  pc := 0x204e23
  step := fun s => s.set 0x204e26 1 ((((s.g 1).setWidth 32) >>> 6).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e26
      (shr_r32_imm8_effect_step 0x204e23 0xe9 0x6 (by decide) (by decide))
      (shr_r32_imm8_effect_exact 0x204e23 0xe9 0x6 (by decide) (by decide))
      h.pc b204e23 rfl rfl
    have z : Changed r k root 0x204e26 1 ((((reg (stage r k) 1).setWidth 32) >>> 6).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204e26 : Site where
  pc := 0x204e26
  step := fun s => s.write 0x204e2e ((s.g 1 <<< 3) + 0x429300) ((memLoad s.ram ((s.g 1 <<< 3) + 0x429300) 64) &&& (s.g 7))
  guard := fun s P => WritableBytes s ((s.g 1 <<< 3) + 0x429300) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.abs (some 1) 3 0x429300).addr (stage r k) 0x204e2e = (s.g 1 <<< 3) + 0x429300 := by
      change (reg (stage r k) 1 <<< 3) + 0x429300 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204e2e (memLoad (stage r k).external ((AddrMode.abs (some 1) 3 0x429300).addr (stage r k) 0x204e2e) 64 &&& (reg (stage r k) 7)) wr
      (and_m64_r64_effect_step_data 0x204e26 0x48 (by decide) 7 (.abs (some 1) 3 0x429300) (by decide) (by decide) (by decide))
      (and_m64_r64_effect_exact_data 0x204e26 0x48 (by decide) 7 (.abs (some 1) 3 0x429300) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root,wr.toBacked⟩ b204e26 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp)
    rw [Backed.load (n := 64) wr.toBacked,stage_ram,addr] at st
    exact u.store g o h.covered st (by rw [u.load 64 g.readable,u.regs])

def i204e2e : Site where
  pc := 0x204e2e
  step := fun s => s.write 0x204e39 (s.g 0 + (s.g 6 <<< 2) + 0x222b48) (0x0#32)
  guard := fun s P => WritableBytes s (s.g 0 + (s.g 6 <<< 2) + 0x222b48) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 0 (some 6) 2 (.d32 0x222b48)).addr (stage r k) 0x204e39 = s.g 0 + (s.g 6 <<< 2) + 0x222b48 := by
      change reg (stage r k) 0 + (reg (stage r k) 6 <<< 2) + 0x222b48 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204e39 (0x0#32) wr
      (mov_m32_imm32_effect_step_data 0x204e2e (.sib 0 (some 6) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide) 0x0)
      (mov_m32_imm32_effect_exact_data 0x204e2e (.sib 0 (some 6) 2 (.d32 0x222b48)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204e2e (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204e39 : Site where
  pc := 0x204e39
  step := fun s => s.go 0x204e00
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump8 o h 0xc5 b204e39 (by decide))

def i204e3b : Site where
  pc := 0x204e3b
  step := fun s => s.set 0x204e42 0 ((0xfffffffffffffffe#64))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e42
      (mov_r64_imm32_effect_step 0x204e3b 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      (mov_r64_imm32_effect_exact 0x204e3b 0x48 0xc0 (by decide) (by decide) (by decide) 0xfffffffe)
      h.pc b204e3b rfl rfl
    have z : Changed r k root 0x204e42 0 ((0xfffffffffffffffe#64)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (rfl)

def i204e42 : Site where
  pc := 0x204e42
  step := fun s => s.go 0x204d4f
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xffffff08 b204e42 (by decide))

def i204e47 : Site where
  pc := 0x204e47
  step := fun s => s.write 0x204e52 (s.g 0 + 0x222ae8) (0x0#64)
  guard := fun s P => WritableBytes s (s.g 0 + 0x222ae8) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222ae8)).addr (stage r k) 0x204e52 = s.g 0 + 0x222ae8 := by
      change reg (stage r k) 0 + 0x222ae8 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204e52 (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x204e47 0x48 (by decide) (.base 0 (.d32 0x222ae8)) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x204e47 0x48 (by decide) (.base 0 (.d32 0x222ae8)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204e47 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204e52 : Site where
  pc := 0x204e52
  step := fun s => s.write 0x204e59 (s.g 2 + 0x0) (0x0#64)
  guard := fun s P => WritableBytes s (s.g 2 + 0x0) 8 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 2 .none).addr (stage r k) 0x204e59 = s.g 2 + 0x0 := by
      change reg (stage r k) 2 + 0x0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204e59 (0x0#64) wr
      (mov_m64_imm32_effect_step_data 0x204e52 0x48 (by decide) (.base 2 .none) (by decide) (by decide) (by decide) 0x0)
      (mov_m64_imm32_effect_exact_data 0x204e52 0x48 (by decide) (.base 2 .none) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204e52 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM64Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204e59 : Site where
  pc := 0x204e59
  step := fun s => s.write 0x204e63 (s.g 0 + 0x222af0) (0x0#32)
  guard := fun s P => WritableBytes s (s.g 0 + 0x222af0) 4 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222af0)).addr (stage r k) 0x204e63 = s.g 0 + 0x222af0 := by
      change reg (stage r k) 0 + 0x222af0 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204e63 (0x0#32) wr
      (mov_m32_imm32_effect_step_data 0x204e59 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide) 0x0)
      (mov_m32_imm32_effect_exact_data 0x204e59 (.base 0 (.d32 0x222af0)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204e59 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM32Imm32Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204e63 : Site where
  pc := 0x204e63
  step := fun s => s.write 0x204e6a (s.g 0 + 0x222b08) (0x0#8)
  guard := fun s P => WritableBytes s (s.g 0 + 0x222b08) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.base 0 (.d32 0x222b08)).addr (stage r k) 0x204e6a = s.g 0 + 0x222b08 := by
      change reg (stage r k) 0 + 0x222b08 = _
      exact (by rw [u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x204e6a (0x0#8) wr
      (mov_m8_imm8_effect_step_data 0x204e63 (.base 0 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      (mov_m8_imm8_effect_exact_data 0x204e63 (.base 0 (.d32 0x222b08)) (by decide) (by decide) (by decide) 0x0)
      ⟨h.pc,wr.valid root⟩ b204e63 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8Imm8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (rfl)

def i204e6a : Site where
  pc := 0x204e6a
  step := fun s => s.set 0x204e6c 0 ((((s.g 0).setWidth 32) ^^^ ((s.g 0).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x204e6c
      (xor_r32_r32_effect_step 0x204e6a 0xc0 (by decide))
      (xor_r32_r32_effect_exact 0x204e6a 0xc0 (by decide))
      h.pc b204e6a rfl rfl
    have z : Changed r k root 0x204e6c 0 ((((reg (stage r k) 0).setWidth 32) ^^^ ((reg (stage r k) 0).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i204e6c : Site where
  pc := 0x204e6c
  step := fun s => s.go 0x204d4f
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (jump32 o h 0xfffffede b204e6c (by decide))

def i206ef0 : Site where
  pc := 0x206ef0
  step := fun s => s.push 0x206ef1 (s.g 5)
  guard := fun s P => StackSlot s P
  sound := by
    intro r k root P s o h map u g
    exact u.push g (Low.push o h (by rw [u.regs]) (u.cell g.cell) 0x55 (by unfold PushOpcode; decide) b206ef0) (u.regs _)

def i206ef1 : Site where
  pc := 0x206ef1
  step := fun s => s.set 0x206ef4 5 ((s.g 4))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206ef4
      (mov_r64_r64_effect_step 0x206ef1 0x48 0xe5 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x206ef1 0x48 0xe5 (by decide) (by decide))
      h.pc b206ef1 rfl rfl
    have z : Changed r k root 0x206ef4 5 ((reg (stage r k) 4)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206ef4 : Site where
  pc := 0x206ef4
  step := fun s => s.set 0x206ef7 0 ((s.g 7))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206ef7
      (mov_r64_r64_effect_step 0x206ef4 0x48 0xf8 (by decide) (by decide))
      (mov_r64_r64_effect_exact 0x206ef4 0x48 0xf8 (by decide) (by decide))
      h.pc b206ef4 rfl rfl
    have z : Changed r k root 0x206ef7 0 ((reg (stage r k) 7)) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206ef7 : Site where
  pc := 0x206ef7
  step := fun s => (s.go 0x206efa).signal 4 ((((s.g 2) &&& (s.g 2)) == 0))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206efa
      (test_r64_r64_effect_step 0x206ef7 0x48 0xd2 (by decide) (by decide))
      (test_r64_r64_effect_exact 0x206ef7 0x48 0xd2 (by decide) (by decide))
      h.pc b206ef7 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : (flags t).ZF = (((reg (stage r k) 2) &&& (reg (stage r k) 2)) == 0) := e.flags.2.2.2.1
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change (flags t).ZF = _
    rw [f]
    exact (by rw [u.regs])

def i206efa : Site where
  pc := 0x206efa
  step := fun s => s.go (if s.bit then 0x206f0c else 0x206efc)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 4 0x10 s.bit (u.cond g (by decide)) b206efa (by decide))

def i206efc : Site where
  pc := 0x206efc
  step := fun s => s.set 0x206efe 1 ((((s.g 1).setWidth 32) ^^^ ((s.g 1).setWidth 32)).setWidth 64)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206efe
      (xor_r32_r32_effect_step 0x206efc 0xc9 (by decide))
      (xor_r32_r32_effect_exact 0x206efc 0xc9 (by decide))
      h.pc b206efc rfl rfl
    have z : Changed r k root 0x206efe 1 ((((reg (stage r k) 1).setWidth 32) ^^^ ((reg (stage r k) 1).setWidth 32)).setWidth 64) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206efe : Site where
  pc := 0x206efe
  step := fun s => s.go 0x206f00
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    exact u.keep (Transfer.alignBytes o h b206efe)

def i206f00 : Site where
  pc := 0x206f00
  step := fun s => s.write 0x206f04 (s.g 0 + (s.g 1 <<< 0) + 0x0) ((s.g 6).setWidth 8)
  guard := fun s P => WritableBytes s (s.g 0 + (s.g 1 <<< 0) + 0x0) 1 P
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    have addr : (AddrMode.sib 0 (some 1) 0 .none).addr (stage r k) 0x206f04 = s.g 0 + (s.g 1 <<< 0) + 0x0 := by
      change reg (stage r k) 0 + (reg (stage r k) 1 <<< 0) + 0x0 = _
      exact (by rw [u.regs,u.regs])
    have wr := u.writeOk g
    rw [←stage_ram,←addr] at wr
    obtain ⟨t,st⟩ := store h 0x206f04 ((reg (stage r k) 6).setWidth 8) wr
      (mov_m8_r8_rex_effect_step_data 0x206f00 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
      (mov_m8_r8_rex_effect_exact_data 0x206f00 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
      ⟨h.pc,wr.valid root⟩ b206f00 (by exact Lift.applyWrites_mem_external _ _ _) rfl
      (by intro j; simp [movM8R8Effect])
    rw [addr] at st
    exact u.store g o h.covered st (by rw [u.regs])

def i206f04 : Site where
  pc := 0x206f04
  step := fun s => s.set 0x206f07 1 ((s.g 1) + 1)
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206f07
      (inc_r64_effect_step 0x206f04 0x48 0xc1 (by decide) (by decide) (by decide))
      (inc_r64_effect_exact 0x206f04 0x48 0xc1 (by decide) (by decide) (by decide))
      h.pc b206f04 rfl rfl
    have z : Changed r k root 0x206f07 1 ((reg (stage r k) 1) + 1) :=
      Fetched.change edge o e.writes (fun j ne => e.agrees.agree (.reg j)
        (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)
    exact u.change z (by rw [u.regs])

def i206f07 : Site where
  pc := 0x206f07
  step := fun s => (s.go 0x206f0a).signal 4 (condHolds 4 (cmpSpec (s.g 2) (s.g 1)))
  guard := fun _ _ => True
  sound := by
    intro r k root P s o h map u g
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨t,edge,e⟩ := plain h 0x206f0a
      (cmp_r64_r64_effect_step 0x206f07 0x48 0xca (by decide) (by decide))
      (cmp_r64_r64_effect_exact 0x206f07 0x48 0xca (by decide) (by decide))
      h.pc b206f07 rfl rfl
    have z := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
    have f : flags t = cmpSpec (reg (stage r k) 2) (reg (stage r k) 1) := exactFlags e.flags
    refine signal (u.keep z) ?_
    rw [cc,(Fetched.result edge o).next o]
    change condHolds 4 (flags t) = _
    rw [f]
    exact (by rw [u.regs,u.regs])

def i206f0a : Site where
  pc := 0x206f0a
  step := fun s => s.go (if (!s.bit) then 0x206f00 else 0x206f0c)
  guard := fun s _ => s.test = 4
  sound := by
    intro r k root P s o h map u g
    exact u.keep (cond8 o h 5 0xf4 (!s.bit) (u.ne g) b206f0a (by decide))

def i206f0c : Site where
  pc := 0x206f0c
  step := fun s => s.pop 0x206f0d 5
  guard := fun s _ => Cell s.ram (s.g 4)
  sound := by
    intro r k root P s o h map u g
    exact u.pop (Low.pop o h (u.regs 4) (u.top g) 0x5d (by unfold PopOpcode; decide) (by decide) b206f0c)

def i206f0d : Site where
  pc := 0x206f0d
  step := fun s => s.set (memLoad s.ram (s.g 4) 64) 4 (s.g 4 + 8)
  guard := fun s _ => Cell s.ram (s.g 4) ∧ (memLoad s.ram (s.g 4) 64).toNat < 2^32
  sound := by
    intro r k root P s o h map u g
    exact u.change (leave o h (u.regs 4) (u.top g.1) g.2 b206f0d) rfl

end Code

open Code
variable {v : View}

structure Segment (r : KernelRun) (k l : Nat) (root : Word) (P : Word → Prop)
    (v : View) : Prop where
  reach : Reached r l root v.pc
  model : Mirrors r l v
  flow : Flow r k l P
  map : Direct.Mapped r l root

theorem beginSegment (P : Word → Prop) (h : Reached r k root p) (map : Direct.Mapped r k root) :
    Segment r k k root P (Code.initial r k p) := ⟨h,beginView,.refl,map⟩

theorem Segment.next (h : Segment r k l root P v) (o : Ordinary r)
    (i : Site) (pc : v.pc = i.pc) (valid : i.guard v (locked P)) :
    Segment r k (l+1) root P (i.step v) := by
  have d := i.sound o (pc ▸ h.reach) h.map h.model valid
  exact ⟨d.1,d.2.1,h.flow.trans (d.2.2.allow (fun _ a => a.1)),
    d.2.2.mapped h.map (fun _ a b => b.2 a)⟩

theorem Segment.dest (h : Segment r k l root P v) (eq : v.pc = p) : Reached r l root p :=
  eq ▸ h.reach

def LowArea (m : Ram) (a : Word) (n : Nat) := Backed m a n ∧ a.toNat + n ≤ 0x1600000

theorem areaRead {m : Ram} {n : Nat} (h : LowArea m a n) (eq : v.ram = m) :
    Readable v a n := by
  subst m
  refine ⟨h.1,?_⟩
  intro j hj
  have := h.2
  exact .inl (by rw [h.1.addr hj]; omega)

theorem areaWrite {m : Ram} {n : Nat} (h : LowArea m a n) (eq : v.ram = m)
    (mask : ∀ j < n, P (a + BitVec.ofNat 64 j)) : WritableBytes v a n (locked P) := by
  subst m
  refine ⟨h.1,h.2,?_⟩
  intro j hj
  refine ⟨mask j hj,?_⟩
  intro t
  have lo : 0x1a00000 ≤ (a + BitVec.ofNat 64 j).toNat := t.1
  rw [h.1.addr hj] at lo
  have := h.2
  omega

def Tables (m : Ram) : Prop :=
  ∀ x : Word, 0x20d000 ≤ x.toNat → x.toNat < 0x629980 → (m[x]?).isSome

theorem Segment.area (h : Segment r k l root P v)
    (live : Tables (r.state k).cpu.external) {n : Nat}
    (lo : 0x20d000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x629980) : LowArea v.ram a n := by
  refine ⟨⟨by omega,Nat.le_trans hi (by decide),?_⟩,by omega⟩
  intro j hj
  have ad := Pipes.small_add (a := a) (i := j) (by omega)
  have hp : Protected (a + BitVec.ofNat 64 j) := .inl (by omega)
  rw [←h.model.mem _ hp]
  exact h.flow.live _ hp (live _ (by omega) (by omega))

theorem Segment.cell (h : Segment r k l root P v)
    (c : Cell (r.state k).cpu.external a) : Cell v.ram a := by
  refine ⟨c.lo,c.hi,?_⟩
  intro j hj
  have := c.hi
  have hp : Protected (a + BitVec.ofNat 64 j) := .inl (by rw [Pipes.small_add (by omega)]; omega)
  rw [←h.model.mem _ hp]
  exact (h.flow.cell c).live j hj

theorem Segment.load (h : Segment r k l root P v)
    {n : Nat} (hi : a.toNat + n/8 ≤ 0x1600000) :
    memLoad (r.state l).cpu.external a n = memLoad v.ram a n :=
  memLoad_eq_of_bytes _ _ _ _ fun j hj => h.model.mem _ (.inl (by rw [Pipes.small_add (by omega)]; omega))

abbrev Slot := Fin 256
abbrev U32 := BitVec 32

def node (i : Slot) : Word := num (0x222ae0 + 8296 * i.val)
def field (m : Ram) (i : Slot) (off : Nat) : U32 := memLoad m (node i + num off) 32
def ident (m : Ram) (i : Slot) := memLoad m (node i) 64
def lengthOf (m : Ram) (i : Slot) := memLoad m (node i + 8) 64
def block (m : Ram) (i : Slot) (j : Nat) := field m i (104 + 4*j)
def bitSet (m : Ram) (b : Nat) :=
  (memLoad m (num (0x429300 + 8*(b/64))) 64).getLsbD (b%64)

theorem node_val (i : Slot) : (node i).toNat = 0x222ae0 + 8296 * i.val := by
  unfold node num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := i.isLt; omega)]

def accessBits (mode owner uid : U32) := (if owner = uid then mode >>> 6 else mode) &&& 7
def permitted (m : Ram) (i : Slot) (uid want : U32) :=
  accessBits (field m i 16) (field m i 20) uid &&& want = want

def child (m : Ram) (dir : U32) (i : Slot) : Prop :=
  i.val ≠ 0 ∧ ident m i ≠ 0 ∧ field m i 28 ≠ 0 ∧ field m i 24 = dir

def callMask (sp : Word) (extra : Word → Prop) (x : Word) := StackPart sp x ∨ extra x

structure Call (r : KernelRun) (k l : Nat) (root pc ret sp : Word) (P : Word → Prop) : Prop where
  entry : Reached r k root pc
  ptr : reg (stage r k) 4 = sp
  saved : Contains (r.state k).cpu.external sp ret
  result : SyscallResult r k l root ret sp (reg (stage r l) 0) (callMask sp P)

structure RamfsPermCb (r : KernelRun) (k l : Nat) (root ret sp : Word) (i : Slot) : Prop
    extends Call r k l root 0x203250 ret sp (fun _ => False) where
  arg : reg (stage r k) 7 = node i
  value : reg (stage r l) 0 =
    if accessBits (field (r.state k).cpu.external i 16) (field (r.state k).cpu.external i 20)
      (lo (stage r k) 6) &&& lo (stage r k) 2 = lo (stage r k) 2 then 1 else 0

structure DirHasChildrenCb (r : KernelRun) (k l : Nat) (root ret sp : Word) (dir : U32) : Prop
    extends Call r k l root 0x204900 ret sp (fun _ => False) where
  arg : lo (stage r k) 7 = dir
  bit : reg (stage r l) 0 = 0 ∨ reg (stage r l) 0 = 1
  found : reg (stage r l) 0 = 1 ↔ ∃ i, child (r.state k).cpu.external dir i

def truncateMask (i : Slot) (x : Word) :=
  RangeMask (node i + 8) 8 x ∨ RangeMask (node i + 104) 8192 x ∨
    RangeMask 0x429300 0x200000 x

def forgetMask (i : Slot) (x : Word) :=
  truncateMask i x ∨ RangeMask (node i) 8 x ∨ RangeMask (node i + 16) 4 x ∨
    RangeMask (node i + 40) 1 x

structure Truncated (m m' : Ram) (i : Slot) : Prop where
  size : lengthOf m' i = 0
  slots : ∀ j < 2048, block m' i j = 0
  bits : ∀ b < 2^24, bitSet m' b = true ↔ bitSet m b = true ∧
    ∀ j < 2048, (block m i j).toNat ≠ b+1

structure RamfsTruncateCb (r : KernelRun) (k l : Nat) (root ret sp : Word) (i : Slot) : Prop
    extends Call r k l root 0x203270 ret sp (truncateMask i) where
  arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val
  done : Truncated (r.state k).cpu.external (r.state l).cpu.external i

def releasable (m : Ram) (i : Slot) := i.val ≠ 0 ∧ ident m i ≠ 0 ∧
  field m i 28 = 0 ∧ field m i 32 = 0

structure RamfsInodePutCb (r : KernelRun) (k l : Nat) (root ret sp : Word) (i : Slot) : Prop
    extends Call r k l root 0x2032e0 ret sp
      (fun x => releasable (r.state k).cpu.external i ∧ forgetMask i x) where
  arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val
  freed : releasable (r.state k).cpu.external i →
    Truncated (r.state k).cpu.external (r.state l).cpu.external i ∧
    ident (r.state l).cpu.external i = 0 ∧ field (r.state l).cpu.external i 16 = 0 ∧
    memLoad (r.state l).cpu.external (node i + 40) 8 = 0

def nameCopy (m m' : Ram) (src dst : Word) : Prop :=
  ∃ n ≤ 60, (n = 60 ∨ memLoad m (src + num n) 8 = 0) ∧
    memLoad m' (dst + num n) 8 = 0 ∧ ∀ j < n, memLoad m (src + num j) 8 ≠ 0 ∧
      memLoad m' (dst + num j) 8 = memLoad m (src + num j) 8

def allocMask (result : Option Slot) (x : Word) :=
  ∃ i, result = some i ∧ (RangeMask (node i) 8296 x ∨ RangeMask 0x4292e0 8 x)

structure InodeAllocCb (r : KernelRun) (k l : Nat) (root ret sp : Word) (out : Option Slot) : Prop
    extends Call r k l root 0x203b60 ret sp (allocMask out) where
  value : reg (stage r l) 0 = (out.map (fun i => num i.val)).getD 0xffffffffffffffe4
  full : out = none ↔ memLoad (r.state k).cpu.external 0x4292e0 64 = 0xffffffffffffffff ∨
    ∀ i : Slot, i.val ≠ 0 → ident (r.state k).cpu.external i ≠ 0
  created : ∀ i, out = some i →
    let m := (r.state k).cpu.external
    let m' := (r.state l).cpu.external
    i.val ≠ 0 ∧ ident m i = 0 ∧ (∀ j : Slot, j.val ≠ 0 → j.val < i.val → ident m j ≠ 0) ∧
    ident m' i = memLoad m 0x4292e0 64 ∧ memLoad m' 0x4292e0 64 = ident m' i + 1 ∧
    lengthOf m' i = 0 ∧ field m' i 16 = lo (stage r k) 2 ∧ field m' i 20 = lo (stage r k) 1 ∧
    field m' i 24 = lo (stage r k) 7 ∧ field m' i 28 = 1 ∧ field m' i 32 = 0 ∧
    nameCopy m m' (reg (stage r k) 6) (node i + 40) ∧ ∀ j < 2048, block m' i j = 0

def resolveMask (s : Cpu) (x : Word) :=
  RangeMask (reg s 2) 256 x ∨ RangeMask (reg s 1) 4 x ∨ RangeMask (reg s 8) 4 x ∨
  RangeMask (reg s 9) 61 x

structure ResolveUserCb (r : KernelRun) (k l : Nat) (root ret sp : Word)
    (slot : Fin 16) (path buf par target leaf : Word) : Prop
    extends Call r k l root 0x203f10 ret sp (resolveMask (stage r k)) where
  args : reg (stage r k) 7 = Roles.procAddr slot ∧ reg (stage r k) 6 = path ∧
    reg (stage r k) 2 = buf ∧ reg (stage r k) 1 = par ∧ reg (stage r k) 8 = target ∧
    reg (stage r k) 9 = leaf
  status : reg (stage r l) 0 = 0 ∨ (reg (stage r l) 0).msb = true
  success : reg (stage r l) 0 = 0 →
    let m := (r.state l).cpu.external
    (memLoad m par 32).toNat < 256 ∧
      (memLoad m target 32 = 0xffffffff ∨ (memLoad m target 32).toNat < 256) ∧
      ∃ n ≤ 60, memLoad m (leaf + num n) 8 = 0

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

def refPtr (idx : U32) :=
  BitVec.ofInt 64 ((idx.setWidth 64).toInt * (0x2068#64).toInt) + 0x222b00

theorem refPtr_val (idx : U32) (bound : idx.toNat < 256) :
    (refPtr idx).toNat = 0x222b00 + 8296 * idx.toNat := by
  have hx : (idx.setWidth 64).toInt = (idx.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega)]
  have hy : (0x2068#64).toInt = 8296 := rfl
  have mul : (idx.toNat : Int) * 8296 = ((8296 * idx.toNat : Nat) : Int) := by omega
  unfold refPtr
  rw [hx,hy,mul,BitVec.ofInt_natCast,BitVec.toNat_add,BitVec.toNat_ofNat]
  change (_ % 2^64 + 0x222b00) % 2^64 = _
  omega

def fileKind (kind : U32) : Prop := kind = 1 ∨ kind = 2
instance (kind : U32) : Decidable (fileKind kind) := inferInstanceAs (Decidable (kind = 1 ∨ kind = 2))

def initialized (m : Ram) (i : Fin 128) (kind idx fl : U32) : Ram :=
  let base := ofileAddr i
  let m := memStore m base (1#32)
  let m := memStore m (base + 4) kind
  let m := memStore m (base + 8) idx
  let m := memStore m (base + 12) fl
  let m := memStore m (base + 16) (0#64)
  if fileKind kind then memStore m (refPtr idx) (memLoad m (refPtr idx) 32 + 1) else m

def FirstEmpty (m : Ram) (i : Fin 128) := ofileRefs m i = 0 ∧
  ∀ j : Fin 128, j.val < i.val → ofileRefs m j ≠ 0

def allocEdit (m : Ram) (idx : U32) (x : Word) : Prop :=
  (∃ i, FirstEmpty m i ∧ OfileBytes i x) ∨
  (0x222ae0 ≤ x.toNat ∧ x.toNat < 0x4292e0 ∧ RangeMask (refPtr idx) 4 x)

def allocReply (m : Ram) (kind idx fl : U32) (ax : Word) (m' : Ram) : Prop :=
  (ax = 0xffffffffffffffe8 ∧ m' = m ∧ ∀ i, ofileRefs m i ≠ 0) ∨
  ∃ i, FirstEmpty m i ∧ ax = num i.val ∧ m' = initialized m i kind idx fl

private def stable (v : View) (g : Gpr → Word) : Prop :=
  ∀ j, callee j → j ≠ 5 → v.g j = g j

private structure Cursor (v : View) (t : Cpu) (m : Ram) (i : Fin 128) : Prop where
  pc : v.pc = 0x202180
  mem : v.ram = m
  base : v.g 9 = ofileAddr i
  num : v.g 10 = Low.num i.val
  kind : (v.g 7).setWidth 32 = lo t 7
  idx : (v.g 6).setWidth 32 = lo t 6
  flags : (v.g 2).setWidth 32 = lo t 2
  obj : v.g 8 = refPtr (lo t 6)
  cond : (v.g 1).setWidth 32 = (lo t 7 + 0xffffffff)
  saved : stable v (reg t)
  prior : ∀ j : Fin 128, j.val < i.val → ofileRefs m j ≠ 0

private def ScanDone (r : KernelRun) (k : Nat) (root : Word) : Prop :=
  let m := (r.state k).cpu.external
  let t := stage r k
  ∃ l v, Segment r k l root (allocEdit m (lo t 6)) v ∧ v.pc = 0x2021dc ∧
    stable v (reg t) ∧ allocReply m (lo t 7) (lo t 6) (lo t 2) (v.g 0) v.ram

private theorem Segment.fileWrite {i : Fin 128} {idx : U32}
    (s : Segment r k l root (allocEdit (r.state k).cpu.external idx) v)
    (live : Tables (r.state k).cpu.external) (first : FirstEmpty (r.state k).cpu.external i)
    (off n : Nat) (bd : off + n ≤ 24) :
    WritableBytes v (ofileAddr i + num off) n (locked (allocEdit (r.state k).cpu.external idx)) := by
  have bo := ofileAddr_bounds i
  have ad := Pipes.small_add (a := ofileAddr i) (i := off) (by omega)
  unfold num
  apply areaWrite (s.area live (by omega) (by omega)) rfl
  intro b hb
  have ab := Pipes.small_add (a := ofileAddr i + BitVec.ofNat 64 off) (i := b) (by omega)
  exact .inl ⟨i,first,by unfold OfileBytes RangeMask; omega⟩

private theorem kindTest (kind : U32) :
    condHolds 7 (cmpSpec (kind + 0xffffffff) 1) = !decide (fileKind kind) := by
  rw [cmpSpec_ja]
  have e := ofile_kind_file_cond kind
  change decide ((kind + 0xffffffff).toNat < 2) = decide (fileKind kind) at e
  rw [←e]
  change decide (1 < _) = _
  rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

private theorem scanHit {i : Fin 128}
    (o : Ordinary r) (live : Tables (r.state k).cpu.external)
    (valid : fileKind (lo (stage r k) 7) → (lo (stage r k) 6).toNat < 256)
    (s : Segment r k l root (allocEdit (r.state k).cpu.external (lo (stage r k) 6)) v)
    (hp : v.pc = 0x202188) (mem : v.ram = (r.state k).cpu.external)
    (base : v.g 9 = ofileAddr i) (iv : v.g 10 = num i.val) (zero : (v.g 11).setWidth 32 = 0)
    (kind : (v.g 7).setWidth 32 = lo (stage r k) 7) (idx : (v.g 6).setWidth 32 = lo (stage r k) 6)
    (fl : (v.g 2).setWidth 32 = lo (stage r k) 2) (obj : v.g 8 = refPtr (lo (stage r k) 6))
    (cond : (v.g 1).setWidth 32 = lo (stage r k) 7 + 0xffffffff)
    (saved : stable v (reg (stage r k))) (first : FirstEmpty (r.state k).cpu.external i) :
    ScanDone r k root := by
  let m := (r.state k).cpu.external
  let t := stage r k
  let mask := allocEdit m (lo t 6)
  have a := s.next o i202188 hp (by
    change WritableBytes v (v.g 9 + 0) 4 (locked mask)
    rw [base]; exact s.fileWrite live first 0 4 (by decide))
  have b := a.next o i20218f rfl (by
    change WritableBytes _ (v.g 9 + 4) 4 (locked mask)
    rw [base]; exact a.fileWrite live first 4 4 (by decide))
  have c := b.next o i202193 rfl (by
    change WritableBytes _ (v.g 9 + 8) 4 (locked mask)
    rw [base]; exact b.fileWrite live first 8 4 (by decide))
  have d := c.next o i202197 rfl (by
    change WritableBytes _ (v.g 9 + 12) 4 (locked mask)
    rw [base]; exact c.fileWrite live first 12 4 (by decide))
  have e := d.next o i20219b rfl (by
    change WritableBytes _ (v.g 9 + 16) 8 (locked mask)
    rw [base]; exact d.fileWrite live first 16 8 (by decide))
  have f := e.next o i2021a3 rfl trivial
  have g := f.next o i2021a6 rfl trivial
  have j := g.next o i2021a9 rfl rfl
  have z : ((v.g 11).setWidth 32 &&& (v.g 11).setWidth 32 == 0) = true := by rw [zero]; decide
  have keep : ∀ j, callee j → j ≠ 5 → put v.g 0 (v.g 10) j = reg t j := by
    intro j cal ne
    have nz : j ≠ 0 := by rw [callee_saved_mem] at cal; rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [put,ite_eq_right nz]; exact saved j cal ne
  let new := memStore (memStore (memStore (memStore (memStore v.ram (v.g 9 + 0)
    (1#32)) (v.g 9 + 4) ((v.g 7).setWidth 32)) (v.g 9 + 8) ((v.g 6).setWidth 32))
    (v.g 9 + 12) ((v.g 2).setWidth 32)) (v.g 9 + 16) (0#64)
  by_cases inc : fileKind (lo (stage r k) 7)
  · have n := j.next o i2021ab (by
      change (if condHolds 7 (cmpSpec ((v.g 1).setWidth 32) 1) then 0x2021c0 else 0x2021ab) = (0x2021ab : Word)
      rw [cond,kindTest,decide_eq_true inc]; rfl) (by
      change WritableBytes _ (v.g 8 + 0) 4 (locked mask)
      rw [obj,addZero]
      have addr := refPtr_val _ (valid inc)
      have lt := valid inc
      apply areaWrite (j.area live (by omega) (by omega)) rfl
      intro q hq
      have ad := Pipes.small_add (a := refPtr (lo (stage r k) 6)) (i := q) (by omega)
      exact .inr ⟨by omega,by omega,by unfold RangeMask t; omega⟩)
    have y := n.next o i2021ae rfl trivial
    have w := y.next o i2021b1 rfl trivial
    have p := w.next o i2021c0 rfl trivial
    have q := p.next o i2021c3 rfl rfl
    refine ⟨_,_,q,?_,?_,.inr ⟨i,first,iv,?_⟩⟩
    · change (if ((v.g 11).setWidth 32 &&& (v.g 11).setWidth 32 == 0) then 0x2021dc else 0x2021c5) = (0x2021dc : Word)
      rw [z]; rfl
    · intro d cal ne
      have nz : d ≠ 0 := by rw [callee_saved_mem] at cal; rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      change put (put v.g 0 (v.g 10)) 0 (v.g 10) d = _
      rw [put,ite_eq_right nz]; exact keep d cal ne
    · change memStore new (v.g 8 + 0) (memLoad new (v.g 8 + 0) 32 + 1) = _
      unfold new initialized
      rw [ite_eq_left inc,mem,kind,fl,idx,base,obj,addZero,addZero]
  · have p := j.next o i2021c0 (by
      change (if condHolds 7 (cmpSpec ((v.g 1).setWidth 32) 1) then 0x2021c0 else 0x2021ab) = (0x2021c0 : Word)
      rw [cond,kindTest,decide_eq_false inc]; rfl) trivial
    have q := p.next o i2021c3 rfl rfl
    refine ⟨_,_,q,?_,keep,.inr ⟨i,first,iv,?_⟩⟩
    · change (if ((v.g 11).setWidth 32 &&& (v.g 11).setWidth 32 == 0) then 0x2021dc else 0x2021c5) = (0x2021dc : Word)
      rw [z]; rfl
    · change new = _
      unfold new initialized
      rw [ite_eq_right inc,mem,kind,fl,idx,base,addZero]

private theorem scanLoop (o : Ordinary r) (live : Tables (r.state k).cpu.external)
    (valid : fileKind (lo (stage r k) 7) → (lo (stage r k) 6).toNat < 256)
    (fuel : Nat) {i : Fin 128} (enough : 128 ≤ i.val + fuel)
    (s : Segment r k l root (allocEdit (r.state k).cpu.external (lo (stage r k) 6)) v)
    (cur : Cursor v (stage r k) (r.state k).cpu.external i) :
    ScanDone r k root := by
  induction fuel generalizing i l v with
  | zero => have := i.isLt; omega
  | succ n ih =>
    let m := (r.state k).cpu.external
    have a := s.next o i202180 cur.pc (by
      change Readable v (v.g 9 + 0) 4
      rw [cur.base,addZero]
      have := ofileAddr_bounds i
      exact areaRead (s.area live (by omega) (by omega)) rfl)
    have b := a.next o i202183 rfl trivial
    have c := b.next o i202186 rfl rfl
    let val := (memLoad v.ram (v.g 9 + 0) 32).setWidth 64
    have read : val.setWidth 32 = ofileRefs m i := by
      unfold val
      rw [lo_of_setWidth64,cur.base,addZero,cur.mem]; rfl
    by_cases free : ofileRefs m i = 0
    · refine scanHit o live valid c ?_ cur.mem cur.base cur.num (read.trans free)
        cur.kind cur.idx cur.flags cur.obj cur.cond ?_ ⟨free,cur.prior⟩
      · change (if !(val.setWidth 32 &&& val.setWidth 32 == 0) then 0x2021c0 else 0x202188) = (0x202188 : Word)
        rw [read,free]; decide
      · intro j cal ne
        change put v.g 11 val j = _
        have nz : j ≠ 11 := by rw [callee_saved_mem] at cal; rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [put,ite_eq_right nz]; exact cur.saved j cal ne
    have notz : (val.setWidth 32 &&& val.setWidth 32 == 0) = false := by
      rw [read,BitVec.and_self,beq_eq_false_iff_ne.mpr free]
    have d := c.next o i2021c0 (by
      change (if !(val.setWidth 32 &&& val.setWidth 32 == 0) then 0x2021c0 else 0x202188) = (0x2021c0 : Word)
      rw [notz]; rfl) trivial
    have e := d.next o i2021c3 rfl rfl
    have f := e.next o i2021c5 (by
      change (if (val.setWidth 32 &&& val.setWidth 32 == 0) then 0x2021dc else 0x2021c5) = (0x2021c5 : Word)
      rw [notz]; rfl) trivial
    have g := f.next o i2021c8 rfl trivial
    have h := g.next o i2021cc rfl trivial
    have j := h.next o i2021d3 rfl rfl
    have save (j : Gpr) (cal : callee j) (ne : j ≠ 5) :
        put (put (put v.g 11 val) 10 (v.g 10 + 1)) 9 (v.g 9 + 24) j = reg (stage r k) j := by
      have nz : j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 11 := by
        rw [callee_saved_mem] at cal; rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      simp only [put,ite_eq_right nz.1,ite_eq_right nz.2.1,ite_eq_right nz.2.2]
      exact cur.saved j cal ne
    have prior (b : Fin 128) (lt : b.val < i.val + 1) : ofileRefs m b ≠ 0 := by
      by_cases eq : b.val = i.val
      · rw [Fin.ext eq]; exact free
      · exact cur.prior b (by omega)
    have next : v.g 10 + 1 = num (i.val + 1) := by rw [cur.num]; exact (BitVec.ofNat_add _ _).symm
    by_cases last : i.val + 1 = 128
    · have end' := j.next o i2021d5 (by
        change (if !(condHolds 4 (cmpSpec (v.g 10 + 1) 128)) then 0x202180 else 0x2021d5) = (0x2021d5 : Word)
        rw [next,last]; decide) trivial
      refine ⟨_,_,end',rfl,?_,.inl ⟨rfl,cur.mem,fun b => prior b (by have := b.isLt; omega)⟩⟩
      intro d cal ne
      have nz : d ≠ 0 := by rw [callee_saved_mem] at cal; rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      change put (put (put (put v.g 11 val) 10 (v.g 10 + 1)) 9 (v.g 9 + 24)) 0 _ d = _
      rw [put,ite_eq_right nz]; exact save d cal ne
    · let ni : Fin 128 := ⟨i.val + 1,by have := i.isLt; omega⟩
      refine ih (i := ni) (by change 128 ≤ i.val+1+n; omega) j
        ⟨?_,cur.mem,?_,next,cur.kind,cur.idx,cur.flags,cur.obj,cur.cond,save,prior⟩
      · change (if !(condHolds 4 (cmpSpec (v.g 10 + 1) 128)) then 0x202180 else 0x2021d5) = (0x202180 : Word)
        have ne : num (i.val+1) ≠ 128 := by
          intro eq
          have h := congrArg BitVec.toNat eq
          change (i.val+1) % 2^64 = 128 at h
          have := i.isLt; omega
        rw [next,condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne.mpr ne]; rfl
      · change v.g 9 + 24 = ofileAddr ni
        rw [cur.base]
        apply BitVec.eq_of_toNat_eq
        have bo := ofileAddr_bounds i
        have ad := Pipes.small_add (a := ofileAddr i) (i := 24) (by omega)
        change (ofileAddr i + 24).toNat = _ at ad
        rw [ad,ofileAddr_val,ofileAddr_val]
        change _ = 0x211d60 + 24*(i.val+1)
        omega

private theorem allocBody (o : Ordinary r) (h : Reached r k root 0x202161)
    (map : Direct.Mapped r k root) (live : Tables (r.state k).cpu.external)
    (valid : fileKind (lo (stage r k) 7) → (lo (stage r k) 6).toNat < 256) :
    ScanDone r k root := by
  let t := stage r k
  have s := beginSegment (allocEdit (r.state k).cpu.external (lo t 6)) h map
  have a := s.next o i202161 rfl trivial
  have b := a.next o i202164 rfl trivial
  have c := b.next o i202167 rfl trivial
  have d := c.next o i202169 rfl trivial
  have e := d.next o i202170 rfl trivial
  have f := e.next o i202177 rfl trivial
  have g := f.next o i20217d rfl trivial
  refine scanLoop o live valid 128 (i := 0) (by decide) g
    ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change (((lo t 10) ^^^ (lo t 10)).setWidth 64) = 0
    rw [BitVec.xor_self]; rfl
  · change (((reg t 7 + 0xffffffffffffffff).setWidth 32).setWidth 64).setWidth 32 =
      lo t 7 + 0xffffffff
    rw [lo_of_setWidth64,BitVec.setWidth_add _ _ (by decide)]; rfl
  · intro j cal ne
    rw [callee_saved_mem] at cal
    rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | contradiction
  · intro j hj; exact False.elim (Nat.not_lt_zero _ hj)

theorem allocEdit_bound {m : Ram} {idx : U32} {x : Word} (h : allocEdit m idx x) :
    x.toNat < 0x1200000 := by
  rcases h with ⟨i,_,fi⟩ | ⟨_,hi,_⟩
  · have := ofileAddr_bounds i; unfold OfileBytes RangeMask at fi; omega
  · omega

structure Allocation (r : KernelRun) (k l : Nat) (root ret : Word) : Prop where
  abi : SyscallResult r k l root ret (reg (stage r k) 4) (reg (stage r l) 0)
    (callMask (reg (stage r k) 4) (allocEdit (r.state k).cpu.external (lo (stage r k) 6)))
  pushed : ∀ x : Word, x.toNat < 0x1600000 → (r.state (k+1)).cpu.external[x]? =
    (memStore (r.state k).cpu.external (reg (stage r k) 4 - 8) (reg (stage r k) 5))[x]?
  outcome : let m := (r.state k).cpu.external
            let t := stage r k
            let pushed := (r.state (k+1)).cpu.external
            (reg (stage r l) 0 = 0xffffffffffffffe8 ∧ (∀ i, ofileRefs m i ≠ 0) ∧
              ∀ x : Word, x.toNat < 0x1600000 → (r.state l).cpu.external[x]? = pushed[x]?) ∨
            ∃ i, FirstEmpty m i ∧ reg (stage r l) 0 = num i.val ∧
              ∀ x : Word, x.toNat < 0x1600000 → (r.state l).cpu.external[x]? =
                (initialized pushed i (lo t 7) (lo t 6) (lo t 2))[x]?

theorem ofile_alloc (o : Ordinary r) (h : Entering r k root 0x202160 ret 1)
    (map : Direct.Mapped r k root) (live : Tables (r.state k).cpu.external)
    (valid : fileKind (lo (stage r k) 7) → (lo (stage r k) 6).toNat < 256) :
    ∃ l, Allocation r k l root ret := by
  let t := stage r k
  let m := (r.state k).cpu.external
  let P := allocEdit m (lo t 6)
  let mask := callMask (reg t 4) P
  have ps : StackSlot (Code.initial r k 0x202160) (locked mask) := by
    refine ⟨h.stack.free.fst,?_⟩
    intro i hi
    have c := h.stack.free.fst
    have lo := c.lo; have hi' := c.hi; have ub := sub8Bound c
    have ad := Pipes.small_add (a := reg t 4 - 8) (i := i) (by unfold t; omega)
    change locked mask (reg t 4 - 8 + BitVec.ofNat 64 i)
    unfold mask t at *
    refine ⟨.inl ⟨by omega,by omega⟩,?_⟩
    intro tab
    have bd : 0x1a00000 ≤ (reg (stage r k) 4 - 8 + BitVec.ofNat 64 i).toNat := tab.1
    omega
  have z := (beginSegment mask h.dest map).next o i202160 rfl ps
  let w := (i202160.step (Code.initial r k 0x202160))
  have z' : Segment r k (k+1) root mask w := z
  let m1 := (r.state (k+1)).cpu.external
  have initialFrame (i : Fin 128) : ofileRefs m1 i = ofileRefs m i := by
    have bo := ofileAddr_bounds i
    have c := h.stack.free.fst
    have cl := c.lo
    exact memLoad_after_store_disjoint (m := m) (a := ofileAddr i) (p := reg (stage r k) 4 - 8)
      (v := reg t 5) 32 (fun x hx => z'.model.mem _ (.inl hx)) (by omega) c.hi (.inl (by omega))
  have first (i) : FirstEmpty m1 i ↔ FirstEmpty m i := by
    simp only [FirstEmpty,initialFrame]
  have e7 : lo (stage r (k+1)) 7 = lo t 7 := congrArg (BitVec.setWidth 32) (z'.model.regs 7)
  have e6 : lo (stage r (k+1)) 6 = lo t 6 := congrArg (BitVec.setWidth 32) (z'.model.regs 6)
  have e2 : lo (stage r (k+1)) 2 = lo t 2 := congrArg (BitVec.setWidth 32) (z'.model.regs 2)
  have live' : Tables (r.state (k+1)).cpu.external :=
    fun x lo hi => z'.flow.live _ (.inl (by omega)) (live x lo hi)
  have ans := allocBody o (z'.dest rfl) z'.map live' (by rw [e7,e6]; exact valid)
  unfold ScanDone at ans
  dsimp only at ans
  rw [e7,e6,e2] at ans
  obtain ⟨l,v,seg,pc,saved,result⟩ := ans
  have mask' : Flow r k l mask := z'.flow.trans (seg.flow.allow (by
    intro x hx
    right
    rcases hx with ⟨i,hi,bi⟩ | hit
    · exact .inl ⟨i,(first i).mp hi,bi⟩
    · exact .inr hit))
  have off (a : Word) (c : Cell m1 a) (j : Nat) (hj : j < 8) :
      ¬ allocEdit m1 (lo t 6) (a + BitVec.ofNat 64 j) := by
    have hi := c.hi; have lo := c.lo
    have ad := Pipes.small_add (a := a) (i := j) (by omega)
    intro hit; have := allocEdit_bound hit; omega
  have rsp : reg (stage r l) 4 = reg t 4 - 8 :=
    (seg.model.regs 4).trans ((saved 4 (by unfold callee; decide) (by decide)).trans (z'.model.regs 4))
  have bp : Contains m1 (reg t 4 - 8) (reg t 5) :=
    ⟨z'.flow.cell h.stack.free.fst,
      memLoad_after_store_self (m := m) (fun x hx => z'.model.mem _ (.inl hx))
        h.stack.free.fst.hi (by decide) (by decide)⟩
  have ret0 := h.stack.words.first
  have rt : Contains m1 (reg t 4) ret := by
    have c := h.stack.free.fst
    have bd := sub8Bound c
    refine ⟨z'.flow.cell ret0.toCell,?_⟩
    exact (memLoad_after_store_disjoint (m := m) (a := reg t 4) (p := reg (stage r k) 4 - 8)
      (v := reg t 5) 64 (fun x hx => z'.model.mem x (.inl hx)) ret0.hi c.hi (.inr bd)).trans ret0.value
  have u := pop o (seg.dest pc) rsp (flowContains seg.flow bp (off _ bp.toCell))
    0x5d (by unfold PopOpcode; decide) (by decide) b2021dc
  have end' := leave o u.dest (u.ptr.trans (BitVec.sub_add_cancel _ _))
    ((flowContains seg.flow rt (off _ rt.toCell)).move u.still.frame) h.low b2021dd
  have st := u.still.trans end'.still
  have ax : reg (stage r (l+2)) 0 = v.g 0 :=
    (end'.other 0 (by decide)).trans ((u.regs 0 (by decide) (by decide)).trans (seg.model.regs 0))
  have image (x : Word) (hx : x.toNat < 0x1600000) :
      (r.state (l+2)).cpu.external[x]? = v.ram[x]? := (st.frame x hx).trans (seg.model.mem x (.inl hx))
  refine ⟨l+2,⟨⟨end'.dest,end'.val,rfl,?_,mask'.trans (.plain st)⟩,
    fun x hx => z'.model.mem x (.inl hx),?_⟩⟩
  · intro j cal ne
    rw [end'.other j ne]
    by_cases eq : j = 5
    · subst j; exact u.val
    · rw [u.regs j eq ne,seg.model.regs,saved j cal eq,z'.model.regs]
      change put (reg t) 4 _ j = _
      rw [put,ite_eq_right ne]
  · dsimp only
    rw [ax]
    rcases result with ⟨bad,eq,full⟩ | ⟨i,free,val,updated⟩
    · exact .inl ⟨bad,fun i => (initialFrame i) ▸ full i,fun x hx => by rw [image x hx,eq]⟩
    · exact .inr ⟨i,(first i).mp free,val,fun x hx => by rw [image x hx,updated]⟩

def authority (x : Word) : Prop :=
  ∃ s : Fin 16, (Roles.procAddr s).toNat + 704 ≤ x.toNat ∧
    x.toNat < (Roles.procAddr s).toNat + 716

def pipeTable (x : Word) := 0x212960 ≤ x.toNat ∧ x.toNat < 0x222ae0
def descriptor (x : Word) := ∃ s f, FdSlotBytes s f x

structure Silent (r : KernelRun) (k l : Nat) : Prop where
  noIssue : ∀ j, k ≤ j → j < l → NoIssue r j
  masks : ∀ j, k ≤ j → j < l → ∀ s : Fin 16, ∀ off : Nat, off = 704 ∨ off = 708 ∨ off = 712 →
    memLoad (r.state (j+1)).cpu.external (Roles.procAddr s + num off) 32 =
      memLoad (r.state j).cpu.external (Roles.procAddr s + num off) 32
  pipes : ∀ d : Harness.Pipe, ∀ j, k ≤ j → j < l → Pipes.Stationary r j d
  waits : ∀ b n, b+n = k → Pipes.Frames r b n → Pipes.Waits r b n (n+(l-k))

theorem silent (fl : Flow r k l P) (off : ∀ x, authority x ∨ pipeTable x → ¬ P x) :
    Silent r k l := by
  have stat (d : Harness.Pipe) : ∀ j, k ≤ j → j < l → Pipes.Stationary r j d := by
    apply flowStationary fl d
    intro x lo hi
    have bd := pipeAddr_bounds (bootPipe d)
    rw [pipeAddr_bootPipe] at bd
    exact off _ (.inr ⟨by omega,by omega⟩)
  refine ⟨fl.quiet,?_,stat,?_⟩
  · intro j lo hi s off0 ho
    have pos := Dispatch.procAddr_val s
    have hs := s.isLt
    have a1 := Pipes.small_add (a := Roles.procAddr s) (i := off0) (by omega)
    apply memLoad_eq_of_bytes
    intro b hb
    unfold num
    have a2 := Pipes.small_add (a := Roles.procAddr s + BitVec.ofNat 64 off0) (i := b) (by omega)
    exact fl.tick _ lo hi _ (by omega) (off _ (.inl ⟨s,by omega,by omega⟩))
  · intro b n start fr
    subst k
    have walk (i : Nat) (hi : b+n+i ≤ l) : Pipes.Waits r b n (n+i) := by
      induction i with
      | zero => exact .refl fr
      | succ i ih =>
        have prev := ih (by omega)
        exact prev.add (.of_all prev.frames (fun d => stat d _ (by omega) (by omega)))
          (fl.quiet _ (by omega) (by omega))
    exact walk _ (by have := fl.order; omega)

structure Preserved (r : KernelRun) (k l : Nat) : Prop extends Silent r k l where
  entries : ∀ s j, fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j
  confined : ConfinedFds (r.state k).cpu.external → ConfinedFds (r.state l).cpu.external

theorem preserve (fl : Flow r k l P) (off : ∀ x, authority x ∨ pipeTable x → ¬ P x)
    (fd : ∀ x, descriptor x → ¬ P x) : Preserved r k l := by
  have keep (s : Fin 16) (j : Fin 32) := fdReadPreserved_of_flow (s := s) (j := j) fl (by
    intro b hb
    have bd := fdAddr_bounds s j
    have ad := Pipes.small_add (a := fdAddr s j) (i := b) (by omega)
    exact fd _ ⟨s,j,by unfold FdSlotBytes RangeMask; omega⟩)
  refine ⟨silent fl off,keep,?_⟩
  intro cf s j d wr val
  rw [(keep s j).1] at val
  rw [(keep s j).2]
  exact cf s j d wr val

def MutMask (sp : Word) (s : Fin 16) (cwd : Bool) (x : Word) :=
  StackPart sp x ∨ RamfsBytes x ∨ (cwd = true ∧ RangeMask (Roles.procAddr s + 724) 4 x)

theorem mut_preserved {s : Fin 16} {cwd : Bool} (flow : Flow r k l (MutMask sp s cwd)) :
    Preserved r k l := by
  have ps := Dispatch.procAddr_val s
  have hs := s.isLt
  have ad : (Roles.procAddr s + 724).toNat = (Roles.procAddr s).toNat + 724 :=
    Pipes.small_add (a := Roles.procAddr s) (i := 724) (by omega)
  apply preserve flow
  · rintro x (⟨t,lo,hi⟩|⟨lo,hi⟩) hit
    · have pt := Dispatch.procAddr_val t
      have ht := t.isLt
      rcases hit with ⟨a,_⟩|⟨a,_⟩|⟨_,a,b⟩ <;> omega
    · rcases hit with ⟨a,_⟩|⟨a,_⟩|⟨_,a,b⟩ <;> omega
  · rintro x ⟨t,f,bt⟩ hit
    have bd := procFdBytes_bounds t (fdSlotBytes_toProcFd t f bt)
    have ht := t.isLt
    rcases hit with ⟨a,_⟩|⟨a,_⟩|⟨_,a,b⟩ <;> omega

def eacces : Word := 0xfffffffffffffff3

def fsFlag (r : KernelRun) (k : Nat) := reg (stage r k) 7 + 0x2c4

structure Denied (r : KernelRun) (k : Nat) (root ret sp : Word) : Prop where
  result : SyscallResult r k (k+4) root ret sp eacces (fun _ => False)
  preserved : Preserved r k (k+4)

private theorem reject {p q : Word} (o : Ordinary r)
    (a : Retained r k root p) (b : Retained r (k+1) root q)
    (mov : Slice q [0x48,0xc7,0xc0,0xf3,0xff,0xff,0xff]) (end' : Slice (q+7) [0xc3])
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) : Denied r k root ret sp := by
  have c : Changed r (k+2) root (q+7) 0 eacces :=
    Trap.mov64Imm32Step o b.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff3 mov
  have st := (a.still.trans b.still).trans c.still
  have d := leave o c.dest (by rw [c.other 4 (by decide),b.regs,a.regs,ptr] :
    reg (stage r (k+3)) 4 = sp) (cell.move st.frame) low end'
  have all := st.trans d.still
  refine ⟨⟨d.dest,d.val,(d.other 0 (by decide)).trans c.val,?_,.plain all⟩,
    preserve (P := fun _ => False) (.plain all) (fun _ _ h => h) (fun _ _ h => h)⟩
  intro j cal ne
  have nz : j ≠ 0 := by
    rw [callee_saved_mem] at cal
    rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (d.other j ne).trans ((c.other j nz).trans ((b.regs j).trans (a.regs j)))

theorem sys_open_denied (o : Ordinary r) (h : Reached r k root 0x203c70)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b203c70 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x203d4d :=
    cond32 o a.dest 4 0xd0 true flag b203c77 (by decide)
  exact reject o a b b203d4d b203d54 ptr cell low

theorem sys_rmdir_denied (o : Ordinary r) (h : Reached r k root 0x2047c0)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b2047c0 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x2047f6 :=
    cond8 o a.dest 4 0x2d true flag b2047c7 (by decide)
  exact reject o a b b2047f6 b2047fd ptr cell low

theorem sys_unlink_denied (o : Ordinary r) (h : Reached r k root 0x204960)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b204960 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x204996 :=
    cond8 o a.dest 4 0x2d true flag b204967 (by decide)
  exact reject o a b b204996 b20499d ptr cell low

theorem sys_rename_denied (o : Ordinary r) (h : Reached r k root 0x204ab0)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b204ab0 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x204b1b :=
    cond8 o a.dest 4 0x62 true flag b204ab7 (by decide)
  exact reject o a b b204b1b b204b22 ptr cell low

theorem sys_chdir_denied (o : Ordinary r) (h : Reached r k root 0x204d20)
    (ptr : reg (stage r k) 4 = sp) (cell : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (rd : Backed (r.state k).cpu.external (fsFlag r k) 4)
    (no : memLoad (r.state k).cpu.external (fsFlag r k) 32 = 0) :
    Denied r k root ret sp := by
  obtain ⟨a,f⟩ := cmpMem32LowStep (a := fsFlag r k) o h (.base 7 (.d32 0x2c4)) (by decide) rfl rfl 0 b204d20 rfl rd
  have flag : cc (stage r (k+1)) 4 = true := by rw [cc,f,no]; decide
  have b : Retained r (k+1) root 0x204d56 :=
    cond8 o a.dest 4 0x2d true flag b204d27 (by decide)
  exact reject o a b b204d56 b204d5d ptr cell low

end RamfsMut
end JobChannel.HTTPS.Agent.Low
