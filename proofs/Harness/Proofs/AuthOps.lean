import Harness.Proofs.AuthBytes
import Harness.Proofs.FdLifecycle
import Harness.Proofs.SyscallDispatch
import Harness.Proofs.SchedBase
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple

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
namespace Dispatch
open Channel
open Sched (M D R Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Trap (mov64Imm32Step pushImm8Step)

variable {r : KernelRun} {k l u depth : Nat}
variable {root ret sp p q pc nr a b c v : Word} {slot : Slot}
variable {P : Word → Prop}

open AuthBytes

def ProcMem (m : Ram) : Prop :=
  ∀ x : Word, 0x20d000 ≤ x.toNat → x.toNat < 0x210b10 → (m[x]?).isSome

def ProcPtr (p : Word) : Prop := 0x20d000 ≤ p.toNat ∧ p.toNat + 0x2cc ≤ 0x210b10

theorem procPtr (s : Slot) : ProcPtr (Roles.procAddr s) := by
  unfold ProcPtr
  rw [procAddr_val]
  omega

theorem ProcMem.flow (h : ProcMem (M r k)) (f : Flow r k l P) : ProcMem (M r l) :=
  fun x lo hi => f.live x (.inl (by omega)) (h x lo hi)

theorem ProcMem.read {x : Word} {n : Nat} (h : ProcMem (M r k))
    (lo : 0x20d000 ≤ x.toNat) (hi : x.toNat + n ≤ 0x210b10) :
    Backed (M r k) x n := by
  refine ⟨by omega, Nat.le_trans hi (by decide), ?_⟩
  intro j hj
  have := Pipes.small_add (a := x) (i := j) (by omega)
  exact h _ (by omega) (by omega)

theorem ProcMem.field {off n : Nat} (h : ProcMem (M r k)) (hp : ProcPtr p)
    (bd : off + n ≤ 0x2cc) : Backed (M r k) (p + num off) n := by
  unfold ProcPtr at hp
  have := Pipes.small_add (a := p) (i := off) (by omega)
  unfold num
  exact h.read (by omega) (by omega)

def SavedBytes (sp : Word) (size : Nat) (x : Word) : Prop :=
  StackPart sp x ∧ sp.toNat ≤ x.toNat + size

theorem pushBytes {w : Word} (s : Pushed r k root q (R r k 4 - 8) w) :
    Flow r k (k+1) (SavedBytes (R r k 4) 8) := by
  have fl := pushFlow s (Nat.le_refl _)
  refine ⟨fl.order, fl.quiet, fl.fixed, fun j lo hi x low _ =>
    s.over.static j lo hi x low, ?_, fl.live⟩
  intro x hx off
  rcases hx with hx | hx
  · rw [s.store x hx]
    apply memStore_getElem?_of_ne
    intro i hi he
    have bd := s.entry.hi
    have lo := s.entry.lo
    have ba := Pipes.small_add (a := R r k 4 - 8) (i := i) (by omega)
    have top := stepUp s.entry
    rw [BitVec.sub_add_cancel] at top
    rw [he] at ba
    exact off ⟨⟨by omega, by omega⟩, by omega⟩
  · exact s.high.ram x hx

theorem stackRead {x : Word} {n : Nat} (f : Flow r k l (StackPart sp))
    (hi : x.toNat + n / 8 ≤ 0x1200000) : D r l x n = D r k x n :=
  Channel.flowMemLoadEq f x n (by omega) (fun j hj hs => by
    have := Pipes.small_add (a := x) (i := j) (by omega)
    have := hs.1
    omega)

theorem fieldRead {off n : Nat} (f : Flow r k l (StackPart sp)) (hp : ProcPtr p)
    (bd : off + n / 8 ≤ 0x2cc) :
    D r l (p + num off) n = D r k (p + num off) n := by
  unfold ProcPtr at hp
  have := Pipes.small_add (a := p) (i := off) (by omega)
  unfold num
  exact stackRead f (by omega)

theorem noRax {j : BitVec 5} (h : callee j) : j ≠ 0 :=
  (by decide +kernel : ∀ i, callee i → i ≠ 0) j h

theorem nrStep (o : Ordinary r) (h : Reached r k root 0x208284)
    (arg : R r k 7 = p) (rd : Backed (M r k) (p+0x270) 8) :
    Changed r k root 0x20828b 8 (D r k (p+0x270) 64) :=
  load64Step o h 0x4c (by decide) 0 (.base 7 (.d32 0x270)) (by decide) rfl rfl b208284
    (by change R r k 7 + 0x270 = p + 0x270; rw [arg]) rd

theorem checkZero (o : Ordinary r) (h : Reached r k root pc)
    (arg : R r k 7 = p) (off : BitVec 32) (valid : (AddrMode.base 7 (.d32 off)).Valid)
    (part : Slice pc (0x83 :: (AddrMode.base 7 (.d32 off)).modrm 7 ::
      ((AddrMode.base 7 (.d32 off)).tail ++ immBytes 8 0)))
    (rd : Backed (M r k) (p + off.signExtend 64) 4)
    (zero : D r k (p + off.signExtend 64) 32 = 0) :
    Retained r k root (pc+7) ∧ cc (stage r (k+1)) 4 = true := by
  obtain ⟨s, f⟩ := cmpMem32LowStep o h (.base 7 (.d32 off)) valid rfl rfl 0 part
    (by change R r k 7 + off.signExtend 64 = p + off.signExtend 64; rw [arg]) rd
  refine ⟨s, ?_⟩
  rw [cc, f, condHolds_4, cmpSpec_ZF]
  exact beq_iff_eq.mpr zero

theorem execReserve (o : Ordinary r) (h : Reached r k root 0x20198d) :
    Changed r k root 0x201991 4 (R r k 4 - 72) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x201991
    (sub_r64_imm8_effect_step 0x20198d 0x48 0xec 0x48 (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact 0x20198d 0x48 0xec 0x48 (by decide) rfl rfl)
    h.pc b20198d rfl rfl
  refine Fetched.change edge o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem pidStep (o : Ordinary r) (h : Reached r k root 0x201e54)
    (arg : R r k 7 = p) (rd : Backed (M r k) (p + 0x2b4) 4) :
    Changed r k root 0x201e5a 0 (num (ramReadU32 (M r k) (p + 0x2b4)).toNat) :=
  load32LowStep o h 0 (.base 7 (.d32 0x2b4)) (by decide) rfl rfl b201e54
    (by change R r k 7 + 0x2b4 = p + 0x2b4; rw [arg]) rd

theorem sys_getpid (o : Ordinary r) (a0 : Entering r k root 0x201e50 ret (depth+1))
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k)) :
    SyscallResult r k (k+5) root ret (R r k 4)
      (num (ramReadU32 (M r k) (p + 0x2b4)).toNat) (SavedBytes (R r k 4) 8) := by
  have s1 : Pushed r k root 0x201e51 (R r k 4 - 8) (R r k 5) :=
    push o a0.dest rfl a0.stack.free.fst 0x55 (by unfold PushOpcode; decide) b201e50
  have s2 : Changed r (k+1) root 0x201e54 5 (R r (k+1) 4) :=
    mov64RRStep o s1.dest 0x48 0xe5 (by decide) rfl b201e51
  have f2 := (pushBytes s1).trans (.plain s2.still)
  have s3 := pidStep o s2.dest ((s2.other 7 (by decide)).trans ((s1.regs 7 (by decide)).trans arg))
    ((mem.flow f2).field (off := 0x2b4) hp (by decide))
  have st := ((a0.stack.push s1).still (s2.still.trans s3.still)
    ((s3.other 4 (by decide)).trans (s2.other 4 (by decide)))).words
  have s4 : Popped r (k+3) root 0x201e5b (R r (k+3) 4) 5 (R r k 5) :=
    pop o s3.dest rfl st.first 0x5d (by unfold PopOpcode; decide) (by decide) b201e5a
  have s5 := leave o s4.dest s4.ptr (st.rest.first.move s4.below) a0.low b201e5b
  refine ⟨s5.dest, ?_, ?_, ?_, f2.trans (.plain ((s3.still.trans s4.still).trans s5.still))⟩
  · exact s5.val.trans (by
      change R r (k+3) 4 + 8 + 8 = _
      rw [show R r (k+3) 4 = R r k 4 - 8 from
        (s3.other 4 (by decide)).trans ((s2.other 4 (by decide)).trans s1.ptr), BitVec.sub_add_cancel])
  · refine (s5.other 0 (by decide)).trans ((s4.regs 0 (by decide) (by decide)).trans
      (s3.val.trans ?_))
    have eq := fieldRead (off := 0x2b4) (n := 32) (f2.allow fun _ h => h.1) hp (by decide)
    rw [num_word_eq_memLoad32, num_word_eq_memLoad32]
    exact congrArg (fun x : BitVec 32 => x.setWidth 64) eq
  · intro j hj h4
    refine (s5.other j h4).trans ?_
    by_cases h5 : j = 5
    · subst j; exact s4.val
    exact (s4.regs j h5 h4).trans ((s3.other j (noRax hj)).trans
      ((s2.other j h5).trans (s1.regs j h4)))

end Dispatch
end JobChannel.HTTPS.Agent.Low
