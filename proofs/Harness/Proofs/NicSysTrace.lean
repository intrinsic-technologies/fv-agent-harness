import Harness.Proofs.CopyFlow
import Harness.Proofs.PipeStackRestore
import X86Proofs.Program.ReadWrite.Store
import Harness.Proofs.NicSysBytes

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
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

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}
abbrev R (r : KernelRun) (k : Nat) := reg (stage r k)
abbrev M (r : KernelRun) (k : Nat) := (r.state k).cpu.external
abbrev D (r : KernelRun) (k : Nat) := memLoad (M r k)

def CpuOnly (r : KernelRun) (k : Nat) (P : Word → Prop) : Prop :=
  r.Covered k ∧ ∃ t, quietResult r k t ∧ ∀ x, ¬ P x → t.external.ram[x]? = (M r k)[x]?

def noneAt (_ : Word) := False
def octets (a x : Word) := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8

def fields (a : Word) (n : Nat) (x : Word) := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n

structure Trace (r : KernelRun) (k l : Nat) (P : Word → Prop) : Prop where
  order : k ≤ l
  cpu : ∀ j, k ≤ j → j < l → CpuOnly r j P

theorem Trace.refl : Trace r k k P := ⟨Nat.le_refl _, by intros; omega⟩

theorem Trace.trans (a : Trace r k l P) (b : Trace r l u P) : Trace r k u P := by
  refine ⟨Nat.le_trans a.order b.order, ?_⟩
  intro j lo hi
  by_cases lt : j < l
  · exact a.cpu j lo lt
  exact b.cpu j (by omega) hi

theorem Trace.allow (t : Trace r k l P) (inc : ∀ x, P x → Q x) : Trace r k l Q := by
  refine ⟨t.order, ?_⟩
  intro j lo hi
  obtain ⟨covj,z,step,same⟩ := t.cpu j lo hi
  exact ⟨covj,z,step,fun x hx => same x (hx ∘ inc x)⟩

theorem Trace.free (t : Trace r k l noneAt) : Trace r k l P :=
  t.allow fun _ h => False.elim h

theorem Trace.beforeStep (t : Trace r k l noneAt) (b : Trace r l u P) : Trace r k u P :=
  t.free.trans b

theorem Trace.afterStep (t : Trace r k l P) (b : Trace r l u noneAt) : Trace r k u P :=
  t.trans b.free

theorem Trace.processorFrame (t : Trace r k l P) (j : Nat) (lo : k ≤ j) (hi : j < l) :
    ∃ out, Device.memory r.env (before r j) = some out ∧
      ∀ x, ¬ P x → out[x]? = (M r j)[x]? := by
  obtain ⟨_,z,step,same⟩ := t.cpu j lo hi
  refine ⟨z.external.ram, ?_, same⟩
  unfold Device.memory
  rw [show Device.processor _ _ = _ from step]
  rfl

theorem Trace.tick (h : Trace r k l P) (o : Ordinary r) {j : Nat} (lo : k ≤ j) (hi : j < l)
    (hx : Protected x) (off : ¬ P x) : (M r (j+1))[x]? = (M r j)[x]? := by
  obtain ⟨covj,t,step,frame⟩ := h.cpu j lo hi
  exact (Device.outside o.booted covj (congrArg Prod.fst step) hx.excluded).trans (frame x off)

theorem Trace.frame (h : Trace r k l P) (o : Ordinary r)
    (hx : Protected x) (off : ¬ P x) : (M r l)[x]? = (M r k)[x]? := by
  have go (i : Nat) (lo : k ≤ i) (hi : i ≤ l) : (M r i)[x]? = (M r k)[x]? := by
    induction lo with
    | refl => rfl
    | @step j lj ih => exact (h.tick o lj hi hx off).trans (ih (by omega))
  exact go l h.order (Nat.le_refl _)

theorem Trace.quiet (h : Trace r k l P) (o : Ordinary r)
    (off : ∀ x, P x → Protected x) (j : Nat) (lo : k ≤ j) (hi : j < l) : NoIssue r j := by
  obtain ⟨_,t,step,frame⟩ := h.cpu j lo hi
  constructor
  intro σ m action sync env empty count
  apply Device.quiet sync env _ empty
  · unfold prints
    rw [show Device.processor _ _ = _ from step]
    exact count
  obtain ⟨b,link,cfg⟩ := actual o.booted r j
  have same : m.bus.cfg = Boot.card r.world.deviceMac :=
    (congrArg NicState.cfg (sync.device.nic.symm.trans link.nic)).trans cfg
  intro mem found y hit
  unfold Device.memory at found
  rw [show Device.processor _ _ = _ from step] at found
  cases found
  rw [same] at hit
  exact (frame y (fun e => (off y e).excluded hit)).symm

theorem Trace.load (h : Trace r k l P) (o : Ordinary r) (a : Word) (n : Nat)
    (bd : a.toNat + n/8 ≤ 0x1600000) (dis : ∀ x, fields a (n/8) x → ¬ P x) :
    D r l a n = D r k a n := by
  apply memLoad_congr
  intro i hi
  have eq := small_add (a := a) (i := i) (by omega)
  exact congrArg (fun u : Option UInt8 => u.getD 0)
    (h.frame o (.inl (by omega)) (dis _ (by unfold fields; omega)))

theorem noLoad (t : Trace r k l noneAt) (o : Ordinary r) (a : Word) (n : Nat)
    (hi : a.toNat + n/8 ≤ 0x1600000) : D r l a n = D r k a n :=
  t.load o _ _ hi (fun _ _ h => h)

theorem Trace.join (h : Trace r k l P) (f : Trace r l u Q) :
    Trace r k u (fun x => P x ∨ Q x) :=
  (h.allow fun _ => Or.inl).trans (f.allow fun _ => Or.inr)

variable {dst : BitVec 5}

structure Put (r : KernelRun) (k : Nat) (root q : Word) (d : BitVec 5) (w : Word) : Prop where
  dest : Reached r (k+1) root q
  trace : Trace r k (k+1) noneAt
  val : R r (k+1) d = w
  other : ∀ j, j ≠ d → R r (k+1) j = R r k j
  still : Still r k (k+1)

structure Keep (r : KernelRun) (k : Nat) (root q : Word) : Prop where
  dest : Reached r (k+1) root q
  trace : Trace r k (k+1) noneAt
  regs : ∀ j, R r (k+1) j = R r k j
  still : Still r k (k+1)

theorem plainTrace (h : Fetched r k root t q) (o : Ordinary r) : Trace r k (k+1) noneAt := by
  letI := binding r k
  refine ⟨Nat.le_succ _, ?_⟩
  intro j lo hi
  rw [show j = k by omega]
  exact ⟨h.covered,t,h.result o,fun x _ => by rw [h.mem,stage_ram]⟩

theorem put (h : Fetched r k root t q) (o : Ordinary r)
    (val : reg t dst = w) (other : ∀ j, j ≠ dst → reg t j = R r k j) :
    Put r k root q dst w :=
  ⟨(h.advance o).dest,plainTrace h o,(h.regs o _).trans val,fun j ne => (h.regs o j).trans (other j ne),
    (h.advance o).still⟩

theorem keep (h : Fetched r k root t q) (o : Ordinary r) (regs : ∀ j, reg t j = R r k j) :
    Keep r k root q :=
  ⟨(h.advance o).dest,plainTrace h o,fun j => (h.regs o j).trans (regs j),(h.advance o).still⟩

theorem storeTrace (o : Ordinary r) (cov : r.Covered k) (h : EffectAt r k root t q a v)
    (hi : a.toNat + n/8 ≤ 2^32) : Trace r k (k+1) (fields a (n/8)) := by
  letI := binding r k
  refine ⟨Nat.le_succ _,?_⟩
  intro j lo up
  rw [show j = k by omega]
  refine ⟨cov,t,h.processor o.booted,?_⟩
  intro y ne
  rw [h.ram,stage_ram]
  apply memStore_getElem?_of_ne
  intro i lt eq
  apply ne
  rw [←eq]
  unfold fields
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

structure Written (r : KernelRun) (k : Nat) (root q a : Word) {n : Nat} (v : BitVec n) : Prop where
  dest : Reached r (k+1) root q
  trace : Trace r k (k+1) (fields a (n/8))
  regs : ∀ j, R r (k+1) j = R r k j
  issue : Device.memory r.env (before r k) = some (memStore (M r k) a v)
  after : ∀ x : Word, x.toNat < 0x1600000 → (M r (k+1))[x]? = (memStore (M r k) a v)[x]?

theorem Written.load (h : Written r k root q a v) (bd : a.toNat + n/8 ≤ 0x1600000)
    (dv : n % 8 = 0) (sz : n ≤ 128) : D r (k+1) a n = v :=
  by
    refine Eq.trans ?_ (memLoad_memStore (M r k) a dv sz v)
    refine memLoad_congr (fun i hi => ?_)
    exact congrArg (fun u : Option UInt8 => u.getD 0) (h.after _ (by rw [small_add (by omega)]; omega))

theorem written (o : Ordinary r) (covered : r.Covered k) (h : @Store (binding r k) root (stage r k) t q a n v)
    (hi : a.toNat + n/8 ≤ 2^32) : Written r k root q a v := by
  letI := binding r k
  have eff : EffectAt r k root t q a v := h.toWriteEdge
  have step : quietResult r k t := eff.processor o.booted
  exact ⟨step.atNext o h.ready h.pc covered,storeTrace o covered eff hi,fun j => by unfold R; rw [step.next o]; exact h.regs j,
    (eff.cpu o.booted).1,fun _ => eff.after o.booted covered⟩

theorem cond8 (o : Ordinary r) (h : Reached r k root p)
    (id : BitVec 4) (d : BitVec 8) (take : Bool) (cond : cc (stage r k) id = take)
    (part : Slice p (jccOpcode8 id :: immBytes 8 d))
    (low : (branchTarget p 2 (d.signExtend 64)).toNat < 2^32) :
    Keep r k root (if take then branchTarget p 2 (d.signExtend 64) else p+2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (if take then branchTarget p 2 (d.signExtend 64) else p+2)
    (jcc_rel8_effect_step p id d)
    (jcc_rel8_effect_exact p id d)
    ⟨h.pc,fun _ => low⟩ part rfl (by rw [←cond]; rfl)
  exact keep step o (fun j => e.agrees.agree (.reg j) (by simp [jccEffect]) rfl)

theorem cond32 (o : Ordinary r) (h : Reached r k root p)
    (id : BitVec 4) (d : BitVec 32) (take : Bool) (cond : cc (stage r k) id = take)
    (part : Slice p (0x0f :: jccOpcode32 id :: immBytes 32 d))
    (low : (branchTarget p 6 (d.signExtend 64)).toNat < 2^32) :
    Keep r k root (if take then branchTarget p 6 (d.signExtend 64) else p+6) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (if take then branchTarget p 6 (d.signExtend 64) else p+6)
    (jcc_rel32_effect_step p id d)
    (jcc_rel32_effect_exact p id d)
    ⟨h.pc,fun _ => low⟩ part rfl (by rw [←cond]; rfl)
  exact keep step o (fun j => e.agrees.agree (.reg j) (by simp [jccEffect]) rfl)

theorem jump8 (o : Ordinary r) (h : Reached r k root p) (d : BitVec 8)
    (part : Slice p (0xeb :: immBytes 8 d))
    (low : (branchTarget p 2 (d.signExtend 64)).toNat < 2^32) :
    Keep r k root (branchTarget p 2 (d.signExtend 64)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  obtain ⟨t,edge,e⟩ := plain h (branchTarget p 2 (d.signExtend 64))
    (jmp_rel8_effect_step_data p d low)
    (jmp_rel8_effect_exact_data p d low)
    h.pc part rfl rfl
  exact keep edge o (fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl)

theorem jump32 (o : Ordinary r) (h : Reached r k root p) (d : BitVec 32)
    (part : Slice p (0xe9 :: immBytes 32 d))
    (low : (branchTarget p 5 (d.signExtend 64)).toNat < 2^32) :
    Keep r k root (branchTarget p 5 (d.signExtend 64)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  obtain ⟨t,edge,e⟩ := plain h (branchTarget p 5 (d.signExtend 64))
    (jmp_rel32_effect_step_data p d low)
    (jmp_rel32_effect_exact_data p d low)
    h.pc part rfl rfl
  exact keep edge o (fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl)

theorem leave (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 = sp) (v : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (part : Slice p [0xc3]) :
    Put r k root ret 4 (sp + 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  have ptr : stackPtr (stage r k) = sp := pos
  have rd := v.stage.writable.toBacked
  rw [←ptr] at rd
  have target : stackTop (stage r k) = ret := by
    change memLoad (stage r k).external (stackPtr (stage r k)) 64 = _
    rw [ptr,v.busValue]
  obtain ⟨t,edge,e⟩ := plain h ret (ret_effect_step_data p) (ret_effect_exact_data p)
    ⟨⟨h.pc,rd.limit,rd⟩,by rw [target]; exact low⟩ part rfl target
  refine put edge o (e.writes.trans (congrArg (· + 8) ptr)) ?_
  exact fun j ne => e.agrees.agree (.reg j) (by simp; exact ne) rfl
theorem popStep (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 = sp) (v : Contains (r.state k).cpu.external sp w)
    (part : Slice p bs) (size : Nat) (dst : BitVec 5)
    (step : letI := binding r k
            letI := fetch root
            letI := data root
            StepEffect (σ := Uart.Bus) (DataPopPre p) (codeRange p bs) (popR64Effect p size dst))
    (exactStep : letI := binding r k
                 letI := fetch root
                 letI := data root
                 StepExact (σ := Uart.Bus) (DataPopPre p) (codeRange p bs) (popR64Effect p size dst)) :
    Popped r k root (p + num size) sp dst w ∧ Trace r k (k+1) noneAt := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ptr : stackPtr (stage r k) = sp := pos
  have rd := v.stage.writable.toBacked
  rw [←ptr] at rd
  obtain ⟨t,edge,e⟩ := plain h (p + num size) step exactStep ⟨h.pc,rd.limit,rd⟩ part rfl rfl
  refine ⟨?_,plainTrace edge o⟩
  refine ⟨Fetched.advance edge o,?_,?_,?_⟩
  · exact (Fetched.regs edge o 4).trans (e.writes.2.trans (congrArg (· + 8) ptr))
  · refine (Fetched.regs edge o dst).trans (e.writes.1.trans ?_)
    change memLoad (stage r k).external (stackPtr (stage r k)) 64 = w
    rw [ptr,v.busValue]
  · intro j ne neq
    exact (Fetched.regs edge o j).trans (e.agrees.agree (.reg j) (by
      simp only [popR64Effect_components,List.mem_cons,List.not_mem_nil,or_false,Component.reg.injEq]
      simp
      exact ⟨ne,neq⟩) rfl)

theorem pop (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 = sp) (v : Contains (r.state k).cpu.external sp w)
    (op : UInt8) (ok : PopOpcode op) (ne : gprNumber 0 0 (opcodeReg op) ≠ 4)
    (slice : Slice p [op]) :
    Popped r k root (p+1) sp (gprNumber 0 0 (opcodeReg op)) w ∧ Trace r k (k+1) noneAt := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact popStep o h pos v slice 1 _ (pop_r64_effect_step_data p op ok ne)
    (pop_r64_effect_exact_data p op ok)

theorem pushStep (o : Ordinary r) (h : Reached r k root p)
    (sp : reg (stage r k) 4 - 8 = a) (room : Cell (r.state k).cpu.external a)
    (part : Slice p bs) (target value : Cpu → Word)
    (step : letI := binding r k
            letI := fetch root
            letI := data root
            StepEffect (DataPushPre p) (codeRange p bs) (pushEffect target value))
    (exactStep : letI := binding r k
                 letI := fetch root
                 letI := data root
                 StepExact (DataPushPre p) (codeRange p bs) (pushEffect target value)) :
    Pushed r k root (target (stage r k)) a (value (stage r k)) ∧ Trace r k (k+1) (octets a) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  have addr : pushAddr (stage r k) = a := sp
  have wr := room.stage.writable
  rw [←addr] at wr
  have pre : DataPushPre p (stage r k) := ⟨h.pc,wr.valid root⟩
  have fetches := part.fetch (s := stage r k) h.code
  obtain ⟨t,st,ready,e⟩ := step _ h.ready.toReady fetches pre
  have mem := exactStep _ h.ready.toReady fetches pre t st
  rw [pushEffect_applyWrites_external] at mem
  have eff : EffectAt r k root t (target (stage r k)) a (value (stage r k)) := by
    rw [←addr]
    refine ⟨st,Ready.active (root := root) ready,e.rip,mem,?_,?_,e.agrees.rest⟩
    · rw [mem,store_ram]
    · rw [mem,store_quiet _ _ _ (fun _ lt => wr.low lt)]
  have result : quietResult r k t := eff.processor o.booted
  refine ⟨?_,storeTrace o h.covered eff (by have := room.hi; change a.toNat + 8 ≤ 2^32; omega)⟩
  refine ⟨result.atNext o eff.ready eff.pc h.covered,room,?_,?_,afterStore o.booted h.covered eff,
    eff.noIssue o.booted room.hi,eff.held o h.covered room.hi⟩
  · rw [result.next o]
    exact Eq.trans (show reg t 4 = pushAddr (stage r k) from e.writes.1) addr
  · intro j ne
    rw [result.next o]
    exact e.agrees.agree (.reg j) (by simp; exact ne) rfl

theorem push (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 - 8 = a) (v : Cell (r.state k).cpu.external a)
    (op : UInt8) (ok : PushOpcode op) (slice : Slice p [op]) :
    Pushed r k root (p+1) a (reg (stage r k) (gprNumber 0 0 (opcodeReg op))) ∧ Trace r k (k+1) (octets a) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact pushStep o h pos v slice _ _ (push_r64_effect_step_data p op ok)
    (push_r64_effect_exact_data p op ok)

theorem pushHi (o : Ordinary r) (h : Reached r k root p)
    (pos : R r k 4 - 8 = a) (v : Cell (M r k) a)
    (op : UInt8) (ok : PushOpcode op) (slice : Slice p [0x41,op]) :
    Pushed r k root (p+2) a (R r k (gprNumber 0 1 (opcodeReg op))) ∧ Trace r k (k+1) (octets a) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact pushStep o h pos v slice _ _ (push_r64_rex_effect_step_data p 0x41 op (by decide) ok)
    (push_r64_rex_effect_exact_data p 0x41 op (by decide) ok)

theorem popHi (o : Ordinary r) (h : Reached r k root p)
    (pos : R r k 4 = sp) (v : Contains (M r k) sp w)
    (op : UInt8) (ok : PopOpcode op) (ne : gprNumber 0 1 (opcodeReg op) ≠ 4)
    (slice : Slice p [0x41,op]) :
    Popped r k root (p+2) sp (gprNumber 0 1 (opcodeReg op)) w ∧ Trace r k (k+1) noneAt := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact popStep o h pos v slice 2 _ (pop_r64_rex_effect_step_data p 0x41 op (by decide) ok ne)
    (pop_r64_rex_effect_exact_data p 0x41 op (by decide) ok)

theorem call (o : Ordinary r) (h : Reached r k root p)
    (pos : R r k 4 - 8 = a) (room : Cell (M r k) a)
    (d : BitVec 32) (part : Slice p (encodeCallRel32 d))
    (low : (branchTarget p 5 (d.signExtend 64)).toNat < 2^32) :
    Pushed r k root (branchTarget p 5 (d.signExtend 64)) a (p+5) ∧ Trace r k (k+1) (octets a) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact pushStep o h pos room part _ _ (call_rel32_effect_step_data p d low)
    (call_rel32_effect_exact_data p d low)

theorem exactFlags {x y : StatusFlags}
    (h : (StatusFlagsOutcome.ofStatusFlags x).Allows y) : y = x := by
  cases x; cases y
  exact StatusFlags.mk.injEq .. |>.mpr h

theorem cmpB {n : Nat} (x y : BitVec n) :
    condHolds 2 (cmpSpec x y) = decide (x.toNat < y.toNat) := rfl

theorem cmpAE {n : Nat} (x y : BitVec n) :
    condHolds 3 (cmpSpec x y) = decide (y.toNat ≤ x.toNat) := by
  change (!decide (x.toNat < y.toNat)) = _
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega

theorem cmpE {n : Nat} (x y : BitVec n) :
    condHolds 4 (cmpSpec x y) = decide (x = y) := by
  rw [condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem cmpNE {n : Nat} (x y : BitVec n) :
    condHolds 5 (cmpSpec x y) = decide (x ≠ y) := by
  rw [condHolds_5,←condHolds_4,cmpE]; simp

theorem cmpA {n : Nat} (x y : BitVec n) :
    condHolds 7 (cmpSpec x y) = decide (y.toNat < x.toNat) := by
  rw [condHolds_7,←condHolds_2,←condHolds_4,cmpB,cmpE,Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
    decide_eq_true_eq,← BitVec.toNat_inj]
  omega

end JobChannel.HTTPS.Agent.Low.NicSys
