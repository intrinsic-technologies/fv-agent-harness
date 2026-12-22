import Harness.Proofs.PipeRingIsolation
import Harness.Proofs.DeviceStepReadiness

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}

structure Count (r : KernelRun) (k : Nat) (d : Pipe) (u : Nat) : Prop where
  live : (sampleAt r (k+1) d).allocated = (sampleAt r k d).allocated
  used : (sampleAt r (k+1) d).buffer.used = u
  cells : ∀ i < chunkMax, (sampleAt r (k+1) d).buffer.atIndex i =
    (sampleAt r k d).buffer.atIndex i
  other : ∀ e, d ≠ e → Stationary r k e

structure Put (r : KernelRun) (k : Nat) (d : Pipe) (i : Nat) (b : UInt8) : Prop where
  live : (sampleAt r (k+1) d).allocated = (sampleAt r k d).allocated
  used : (sampleAt r (k+1) d).buffer.used = (sampleAt r k d).buffer.used
  byte : (sampleAt r (k+1) d).buffer.atIndex i = b
  cells : ∀ l < chunkMax, l ≠ i → (sampleAt r (k+1) d).buffer.atIndex l =
    (sampleAt r k d).buffer.atIndex l
  other : ∀ e, d ≠ e → Stationary r k e

theorem After.count {u : BitVec 32} (h : After r k (base d + 16) u) :
    Count r k d u.toNat := by
  have bd := baseLow d
  have off := countVal d
  constructor
  · exact congrArg (fun w : UInt32 => w == 1)
      (h.wordApart (x := base d) (by omega) (by omega) (by omega))
  · exact h.word (by omega)
  · intro l hl
    have addr := cellVal d hl
    unfold chunkMax at hl
    exact h.away (x := cell d l) (by omega) (by omega) (by omega)
  · intro e ne
    exact h.other ne (by omega)

theorem After.put {b : BitVec 8} (h : After r k (cell d i) b) (hi : i < chunkMax) :
    Put r k d i (UInt8.ofBitVec b) := by
  have bd := baseLow d
  have off := cellVal d hi
  have cnt := countVal d
  unfold chunkMax at hi
  constructor
  · exact congrArg (fun w : UInt32 => w == 1)
      (h.wordApart (x := base d) (by omega) (by omega) (by omega))
  · exact congrArg UInt32.toNat
      (h.wordApart (x := base d+16) (by omega) (by omega) (by omega))
  · exact h.byte (by omega)
  · intro l hl ne
    have addr := cellVal d hl
    unfold chunkMax at hl
    exact h.away (x := cell d l) (by omega) (by omega) (by omega)
  · intro e ne
    exact h.other ne (by omega)

theorem After.cursor {u : BitVec 32} (h : After r k (base d + 12) u) :
    (sampleAt r (k+1) d).buffer.head = u.toNat ∧ ∀ e, Stationary r k e := by
  have bd := baseLow d
  have off := headVal d
  have cnt := countVal d
  refine ⟨h.word (by omega),?_⟩
  intro e
  by_cases ne : d = e
  · subst e
    constructor
    · exact congrArg (fun w : UInt32 => w == 1)
        (h.wordApart (x := base d) (by omega) (by omega) (by omega))
    · exact congrArg UInt32.toNat
        (h.wordApart (x := base d+16) (by omega) (by omega) (by omega))
    · intro l hl
      have addr := cellVal d hl
      unfold chunkMax at hl
      exact h.away (x := cell d l) (by omega) (by omega) (by omega)
  · exact h.other ne (by omega)

def scratch (i : Nat) : Word := 0x629980 + BitVec.ofNat 64 i

theorem scratchVal (hi : i < chunkMax) : (scratch i).toNat = 0x629980 + i := by
  unfold chunkMax at hi
  exact small_add (a := 0x629980) (i := i) (by change 0x629980 + i < _; omega)

theorem After.scratchByte {b : BitVec 8} (h : After r k (scratch i) b) (hi : i < chunkMax) :
    ramReadByte (r.state (k+1)).cpu.external (scratch i) = UInt8.ofBitVec b ∧
    ∀ e, Stationary r k e := by
  have off := scratchVal hi
  unfold chunkMax at hi
  refine ⟨h.byte (by omega),?_⟩
  intro e
  have bd := baseLow e
  exact h.apart (by omega) (by omega)

end JobChannel.HTTPS.Agent.Pipes
