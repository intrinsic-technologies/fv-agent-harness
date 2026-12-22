import Harness.Proofs.ForkMemory
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.MovLoad.Triple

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
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem keepLoad (fl : Flow r k l P) (a : Word) (n : Nat) (hi : a.toNat + n/8 ≤ 0x1600000)
    (off : ∀ x, RangeMask a (n/8) x → ¬ P x) :
    memLoad (M r l) a n = memLoad (M r k) a n := by
  apply flowMemLoadEq fl a n hi
  intro j hj
  apply off
  unfold RangeMask; rw [small_add (by omega)]; omega

theorem keepBank (b : Sched.Bank r k) (fl : Flow r k l P)
    (small : ∀ x, P x → x.toNat < 0x1600000) : Sched.Bank r l := by
  apply b.move (fun x hx => fl.live x (.inl hx))
  intro x hx; apply fl.frame x (.inr hx)
  intro hit; have := small x hit; unfold remoteByte at hx; omega

theorem callBytes (o : Ordinary r) (h : Reached r k root p)
    (ptr : reg (stage r k) 4 = sp) (room : Space (M r k) sp 2)
    {c : Bool} (args : ByteArgs (M r k) c a b n) (di : reg (stage r k) 7 = a)
    (si : reg (stage r k) 6 = b) (dx : reg (stage r k) 2 = num n)
    (disp : BitVec 32) (code : Slice p (encodeCallRel32 disp))
    (tgt : branchTarget p 5 (disp.signExtend 64) = byteFn c) (low : (p+5).toNat < 2^32) :
    ∃ l, Reached r l root (p+5) ∧
      (∀ j, callee j → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (ByteWrites sp a n) ∧
      ∀ j < n, memLoad (M r l) (a + num j) 8 = byteValue (M r k) c b j := by
  have t := call o h (by rw [ptr]) room.fst disp code (by rw [tgt]; cases c <;> decide)
  rw [tgt] at t
  have bd := sub8Bound room.fst
  have fl := Flow.push t bd
  obtain ⟨l,out,copy⟩ := lowBytes o t.dest t.ptr ⟨t.keep room.fst,t.top⟩ (fl.cell room.rest.fst) low
    (args.flow fl) ((t.regs 7 (by decide)).trans di) ((t.regs 6 (by decide)).trans si) ((t.regs 2 (by decide)).trans dx)
  refine ⟨l,out.dest,?_,(fl.allow fun _ => Or.inl).trans (out.flow.allow ?_),?_⟩
  · intro j hj
    by_cases eq : j = 4
    · subst j; exact out.rsp.trans ((BitVec.sub_add_cancel sp 8).trans ptr.symm)
    exact (out.callee j hj eq).trans (t.regs j eq)
  · intro x hx; exact hx.imp_left fun hs => ⟨hs.1,by have := hs.2; omega⟩
  · intro j hj; exact (copy j hj).trans (args.read (fl.allow fun _ => Or.inl) hj)

theorem cmpGlobal (o : Ordinary r) (h : Reached r k root p)
    (disp : BitVec 32) (part : Slice p (0x39 :: (AddrMode.rip disp).modrm 0 :: (AddrMode.rip disp).tail))
    (eq : (AddrMode.rip disp).addr (stage r k) (p+6) = a)
    (rd : Backed (M r k) a 4) :
    Retained r k root (p+6) ∧ flags (stage r (k+1)) =
      cmpSpec (memLoad (M r k) a 32) (lo (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p+6)
    (cmp_m32_r32_effect_step_data p 0 (.rip disp) True.intro rfl rfl)
    (cmp_m32_r32_effect_exact_data p 0 (.rip disp) True.intro rfl rfl) ⟨h.pc,b.limit,b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external ((AddrMode.rip disp).addr (stage r k) (p+6)) 32)
      (lo (stage r k) 0) := exactFlags e.flags
  change flags t = _
  rw [z,Backed.load (n := 32) b,stage_ram]

theorem readChild (o : Ordinary r) (h : Reached r k root 0x2015c3)
    (eq : (AddrMode.sib 12 none 0 (.d32 0x20d4c4)).addr (stage r k) 0x2015cb = a)
    (rd : Backed (M r k) a 4) :
    Changed r k root 0x2015cb 0 ((memLoad (M r k) a 32).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x2015cb
    (mov_r32_m32_effect_step_data 0x2015c3 0x41 (by decide) 0 (.sib 12 none 0 (.d32 0x20d4c4)) (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x2015c3 0x41 (by decide) 0 (.sib 12 none 0 (.d32 0x20d4c4)) (by decide) rfl rfl)
    ⟨h.pc,b.limit,b⟩ b2015c3 rfl rfl
  have z : reg t 0 = (memLoad (stage r k).external
      ((AddrMode.sib 12 none 0 (.d32 0x20d4c4)).addr (stage r k) 0x2015cb) 32).setWidth 64 := e.writes
  rw [Backed.load (n := 32) b,stage_ram] at z
  exact Fetched.change step o z (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl)

theorem rangeSelf (h : a.toNat + n ≤ 0x1600000) :
    ∀ j < n, RangeMask a n (a + BitVec.ofNat 64 j) := by
  intro j hj; unfold RangeMask; rw [small_add (by omega)]; omega

structure Wrote (r : KernelRun) (k : Nat) (root q a : Word) {n : Nat} (v : BitVec n) : Prop where
  dest : Reached r (k+1) root q
  regs : ∀ j, reg (stage r (k+1)) j = reg (stage r k) j
  flow : Flow r k (k+1) (RangeMask a (n/8))
  val : memLoad (M r (k+1)) a n = v

theorem wrote {n : Nat} {v : BitVec n} (hi : a.toNat + n/8 ≤ 0x1600000)
    (div : n%8 = 0) (sz : n ≤ 128)
    (out : Reached r (k+1) root q ∧ (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
      Flow r k (k+1) (RangeMask a (n/8)) ∧
      (∀ x : Word, x.toNat < 0x1600000 → (M r (k+1))[x]? = (memStore (M r k) a v)[x]?)) :
    Wrote r k root q a v :=
  ⟨out.1,out.2.1,out.2.2.1,memLoad_after_store_self out.2.2.2 hi div sz⟩

theorem writeEax (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : 0 = am.rexX) (hb : 1 = am.rexB)
    (code : Slice p (0x41 :: 0x89 :: am.modrm 0 :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (M r k) a 4) (hi : a.toNat + 4 ≤ 0x1200000) :
    Wrote r k root (p + num (3 + am.tail.length)) a (lo (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  have w : Writable (stage r k).external.ram a 4 := by rw [stage_ram]; exact wr
  rw [←eq] at w
  obtain ⟨t,st⟩ := store h (p + num (3 + am.tail.length)) (lo (stage r k) 0) w
    (mov_m32_r32_effect_step_data p 0x41 (by decide) 0 am hv hx hb)
    (mov_m32_r32_effect_exact_data p 0x41 (by decide) 0 am hv hx hb)
    ⟨h.pc,w.valid root⟩ code
    (Lift.applyWrites_mem_external _ _ _)
    rfl (by intro j; simp)
  rw [eq] at st
  exact wrote (by omega) (by decide) (by decide) (lowStoreFlow o h.covered st hi (rangeSelf (by omega)))

theorem clearDword (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : 0 = am.rexX) (hb : 1 = am.rexB)
    (code : Slice p (0x41 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0)))
    (eq : am.addr (stage r k) (p + num (7 + am.tail.length)) = a)
    (wr : Writable (M r k) a 4) (hi : a.toNat + 4 ≤ 0x1200000) :
    Wrote r k root (p + num (7 + am.tail.length)) a (0#32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  have w : Writable (stage r k).external.ram a 4 := by rw [stage_ram]; exact wr
  rw [←eq] at w
  obtain ⟨t,st⟩ := store h (p + num (7 + am.tail.length)) (0#32) w
    (mov_m32_imm32_rex_effect_step_data p 0x41 (by decide) am hv hx hb 0)
    (mov_m32_imm32_rex_effect_exact_data p 0x41 (by decide) am hv hx hb 0)
    ⟨h.pc,w.valid root⟩ code
    (Lift.applyWrites_mem_external _ _ _)
    rfl (by intro j; simp [movM32Imm32Effect])
  rw [eq] at st
  exact wrote (by omega) (by decide) (by decide) (lowStoreFlow o h.covered st hi (rangeSelf (by omega)))

theorem clearQword (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : 0 = am.rexX) (hb : 1 = am.rexB)
    (code : Slice p (0x49 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0)))
    (eq : am.addr (stage r k) (p + num (7 + am.tail.length)) = a)
    (wr : Writable (M r k) a 8) (hi : a.toNat + 8 ≤ 0x1200000) :
    Wrote r k root (p + num (7 + am.tail.length)) a (0#64) :=
  wrote (by omega) (by decide) (by decide)
    (store64Imm32Step o h 0x49 (by decide) am hv hx hb 0 code eq wr hi (rangeSelf (by omega)))

theorem publish (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : 0 = am.rexX) (hb : 1 = am.rexB)
    (code : Slice p (0x41 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 1)))
    (eq : am.addr (stage r k) (p + num (7 + am.tail.length)) = a)
    (wr : Writable (M r k) a 4) (hi : a.toNat + 4 ≤ 0x1200000) :
    Wrote r k root (p + num (7 + am.tail.length)) a (1#32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  have w : Writable (stage r k).external.ram a 4 := by rw [stage_ram]; exact wr
  rw [←eq] at w
  obtain ⟨t,st⟩ := store h (p + num (7 + am.tail.length)) (1#32) w
    (mov_m32_imm32_rex_effect_step_data p 0x41 (by decide) am hv hx hb 1)
    (mov_m32_imm32_rex_effect_exact_data p 0x41 (by decide) am hv hx hb 1)
    ⟨h.pc,w.valid root⟩ code
    (Lift.applyWrites_mem_external _ _ _)
    rfl (by intro j; simp [movM32Imm32Effect])
  rw [eq] at st
  exact wrote (by omega) (by decide) (by decide) (lowStoreFlow o h.covered st hi (rangeSelf (by omega)))

end Channel
end JobChannel.HTTPS.Agent.Low
