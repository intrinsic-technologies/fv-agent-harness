import Harness.Proofs.CopyABI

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
variable {u l : Nat} {w : Word} {mem mem' : Ram}

variable {dst : BitVec 5} {sp ret : Word}

structure Contains (m : Ram) (a w : Word) : Prop extends Cell m a where
  value : memLoad m a 64 = w

theorem Contains.move (v : Contains mem a w) (eq : Below mem' mem) : Contains mem' a w :=
  ⟨v.transport eq,(v.load eq).trans v.value⟩

theorem Contains.above (v : Contains mem a w) (ge : sp.toNat ≤ a.toNat)
    (eq : Above mem' mem sp) : Contains mem' a w := by
  have hi := v.hi
  have same (i : Nat) (lt : i < 8) :
      mem'[a + BitVec.ofNat 64 i]? = mem[a + BitVec.ofNat 64 i]? :=
    eq _ (by rw [small_add (by omega)]; omega) (by rw [small_add (by omega)]; omega)
  refine ⟨⟨v.lo,hi,?_⟩,?_⟩
  · intro i lt
    rw [same i lt]
    exact v.live i lt
  · rw [←v.value]
    have each : ∀ i ∈ List.range (64/8), memByte mem' (a + BitVec.ofNat 64 i) =
        memByte mem (a + BitVec.ofNat 64 i) := by
      intro j hj
      change (mem'[_]?).getD 0 = (mem[_]?).getD 0
      rw [same j (List.mem_range.mp hj)]
    unfold memLoad
    generalize (0 : BitVec 64) = init
    revert each
    induction List.range (64/8) generalizing init with
    | nil => intro; rfl
    | cons i is ih =>
      intro all
      rw [List.foldl_cons,List.foldl_cons,all i List.mem_cons_self]
      exact ih _ fun j mem => all _ (List.mem_cons_of_mem _ mem)

theorem Contains.busValue (v : Contains (r.state k).cpu.external a w) :
    memLoad (stage r k).external a 64 = w := by
  rw [Backed.load (n := 64) v.stage.writable.toBacked,stage_ram]
  exact v.value

structure Popped (r : KernelRun) (k : Nat) (root p sp : Word) (d : BitVec 5)
    (v : Word) : Prop extends Next r k root p where
  ptr : reg (stage r (k+1)) 4 = sp + 8
  val : reg (stage r (k+1)) d = v
  regs : ∀ j, j ≠ d → j ≠ 4 → reg (stage r (k+1)) j = reg (stage r k) j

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
    Popped r k root (p + num size) sp dst w := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ptr : stackPtr (stage r k) = sp := pos
  have rd := v.stage.writable.toBacked
  rw [←ptr] at rd
  obtain ⟨t,edge,e⟩ := plain h (p + num size) step exactStep ⟨h.pc,rd.limit,rd⟩ part rfl rfl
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
    Popped r k root (p+1) sp (gprNumber 0 0 (opcodeReg op)) w := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact popStep o h pos v slice 1 _ (pop_r64_effect_step_data p op ok ne)
    (pop_r64_effect_exact_data p op ok)

theorem popHi (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 = sp) (v : Contains (r.state k).cpu.external sp w)
    (op : UInt8) (ok : PopOpcode op) (ne : gprNumber 0 1 (opcodeReg op) ≠ 4)
    (slice : Slice p [0x41,op]) :
    Popped r k root (p+2) sp (gprNumber 0 1 (opcodeReg op)) w := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact popStep o h pos v slice 2 _ (pop_r64_rex_effect_step_data p 0x41 op (by decide) ok ne)
    (pop_r64_rex_effect_exact_data p 0x41 op (by decide) ok)

theorem leave (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 = sp) (v : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32) (part : Slice p [0xc3]) :
    Changed r k root ret 4 (sp + 8) := by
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
  refine Fetched.change edge o (e.writes.trans (congrArg (· + 8) ptr)) ?_
  exact fun j ne => e.agrees.agree (.reg j) (by simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
