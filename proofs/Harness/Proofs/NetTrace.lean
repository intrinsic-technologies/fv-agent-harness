import Harness.Proofs.DispatchOps

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

namespace Net
open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}
abbrev R (r : KernelRun) (k : Nat) := reg (stage r k)
abbrev M (r : KernelRun) (k : Nat) := (r.state k).cpu.external
abbrev D (r : KernelRun) (k : Nat) := memLoad (M r k)

def CpuOnly (r : KernelRun) (k : Nat) (P : Word → Prop) : Prop :=
  r.Covered k ∧ ∃ t, quietResult r k t ∧ ∀ x, ¬ P x → t.external.ram[x]? = (M r k)[x]?

def noneAt (_ : Word) := False
def octets (a x : Word) := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8

structure Trace (r : KernelRun) (k l : Nat) (P : Word → Prop) : Prop extends Flow r k l P where
  cpu : ∀ j, k ≤ j → j < l → CpuOnly r j P

theorem Trace.refl : Trace r k k P := ⟨.refl, by intros; omega⟩

theorem Trace.trans (a : Trace r k l P) (b : Trace r l u P) : Trace r k u P := by
  refine ⟨a.toFlow.trans b.toFlow, ?_⟩
  intro j lo hi
  by_cases lt : j < l
  · exact a.cpu j lo lt
  exact b.cpu j (by omega) hi

theorem Trace.allow (t : Trace r k l P) (inc : ∀ x, P x → Q x) : Trace r k l Q := by
  refine ⟨t.toFlow.allow inc, ?_⟩
  intro j lo hi
  obtain ⟨covj,z,step,same⟩ := t.cpu j lo hi
  exact ⟨covj,z,step,fun x hx => same x (hx ∘ inc x)⟩

theorem Trace.free (t : Trace r k l noneAt) : Trace r k l P :=
  t.allow fun _ h => False.elim h

theorem Trace.beforeStep (t : Trace r k l noneAt) (b : Trace r l u P) : Trace r k u P :=
  t.free.trans b

theorem Trace.afterStep (t : Trace r k l P) (b : Trace r l u noneAt) : Trace r k u P :=
  t.trans b.free

def Stable (r : KernelRun) (k l : Nat) (x : Word) :=
  ∀ j, k ≤ j → j < l → ∀ out, Device.memory r.env (before r j) = some out →
    (M r (j+1))[x]? = out[x]?

theorem Trace.same (t : Trace r k l P) (o : Ordinary r) (off : ¬ P x)
    (device : (Boot.card r.world.deviceMac).writable x → Stable r k l x) :
    (M r l)[x]? = (M r k)[x]? := by
  have go : ∀ i, k ≤ i → i ≤ l → (M r i)[x]? = (M r k)[x]? := by
    intro i start
    induction start with
    | refl => exact fun _ => rfl
    | @step j lo ih =>
      intro hi
      obtain ⟨covj,z,step,same⟩ := t.cpu j lo hi
      refine Eq.trans ?_ ((same x off).trans (ih (by omega)))
      by_cases hit : (Boot.card r.world.deviceMac).writable x
      · apply device hit j lo hi
        unfold Device.memory
        rw [show Device.processor _ _ = _ from step]
        rfl
      exact Device.outside o.booted covj (congrArg Prod.fst step) hit
  exact go l t.order (Nat.le_refl _)

theorem Trace.below (t : Trace r k l noneAt) : Below (M r l) (M r k) :=
  fun x hx => t.frame x (.inl hx) id

theorem Trace.slot (t : Trace r k l P) (c : Contains (M r k) a w)
    (sep : ∀ x, octets a x → ¬ P x) : Contains (M r l) a w := by
  refine ⟨t.cell c.toCell, Eq.trans (memLoad_congr ?_) c.value⟩
  intro i hi
  have bd := c.hi
  change i < 8 at hi
  have e := small_add (a := a) (i := i) (by omega)
  simp only [memByte, PhysicalMemory.read]
  rw [t.frame _ (.inl (by rw [e]; omega)) (sep _ (by unfold octets; rw [e]; omega))]

variable {dst : BitVec 5}

structure Put (r : KernelRun) (k : Nat) (root q : Word) (d : BitVec 5) (w : Word) : Prop where
  dest : Reached r (k+1) root q
  trace : Trace r k (k+1) noneAt
  val : R r (k+1) d = w
  other : ∀ j, j ≠ d → R r (k+1) j = R r k j

structure Keep (r : KernelRun) (k : Nat) (root q : Word) : Prop where
  dest : Reached r (k+1) root q
  trace : Trace r k (k+1) noneAt
  regs : ∀ j, R r (k+1) j = R r k j

theorem plainTrace (h : Fetched r k root t q) (o : Ordinary r) : Trace r k (k+1) noneAt := by
  letI := binding r k
  refine ⟨.plain (h.advance o).still, ?_⟩
  intro j lo hi
  rw [show j = k by omega]
  exact ⟨h.covered,t,h.result o,fun x _ => by rw [h.mem,stage_ram]⟩

theorem put (h : Fetched r k root t q) (o : Ordinary r)
    (val : reg t dst = w) (other : ∀ j, j ≠ dst → reg t j = R r k j) :
    Put r k root q dst w :=
  ⟨(h.advance o).dest,plainTrace h o,(h.regs o _).trans val,fun j ne => (h.regs o j).trans (other j ne)⟩

theorem keep (h : Fetched r k root t q) (o : Ordinary r) (regs : ∀ j, reg t j = R r k j) :
    Keep r k root q :=
  ⟨(h.advance o).dest,plainTrace h o,fun j => (h.regs o j).trans (regs j)⟩

theorem storedTrace (o : Ordinary r) (cov : r.Covered k) (h : EffectAt r k root t q a (n := 64) w)
    (hi : a.toNat + 8 ≤ 0x1600000) : Trace r k (k+1) (octets a) := by
  letI := binding r k
  have result : quietResult r k t := h.processor o.booted
  have same (x : Word) (ne : ¬ octets a x) : t.external.ram[x]? = (M r k)[x]? := by
    rw [h.ram,stage_ram]
    apply memStore_getElem?_of_ne
    intro j hj eq
    change j < 8 at hj
    have addr := small_add (a := a) (i := j) (by omega)
    rw [eq] at addr
    unfold octets at ne
    omega
  have frame (x : Word) (hx : Protected x) (ne : ¬ octets a x) :
      (M r (k+1))[x]? = (M r k)[x]? :=
    (Device.outside o.booted cov (congrArg Prod.fst result) hx.excluded).trans (same x ne)
  refine ⟨⟨by omega,?_,(h.held o cov hi).fixed,?_,frame,?_⟩,?_⟩
  · intro j lo up
    rw [show j = k by omega]
    exact h.noIssue o.booted hi
  · intro j lo up x low ne
    rw [show j = k by omega]
    exact frame x (.inl (by omega)) ne
  · intro x hx live
    rw [Device.outside o.booted cov (congrArg Prod.fst result) hx.excluded]
    change (t.external.ram[x]?).isSome
    rw [h.ram,stage_ram]
    exact memStore_isSome _ _ _ _ live
  · intro j lo up
    rw [show j = k by omega]
    exact ⟨cov,t,result,same⟩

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
  refine ⟨?_,storedTrace o h.covered eff room.hi⟩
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

end Net
end JobChannel.HTTPS.Agent.Low
