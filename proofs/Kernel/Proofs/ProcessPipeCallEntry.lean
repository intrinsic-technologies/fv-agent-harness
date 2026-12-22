import Kernel.Proofs.ProcessPipeCallArguments
import Kernel.Proofs.ProcessPipeCallAttribution
import Kernel.Proofs.UserStateRegion

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
set_option autoImplicit false
set_option maxRecDepth 8192

structure ScalarIssue (s : TraceStates) (k : Nat) (i : Slot) (j : Nat) (p : Rings.Pipe)
    (wr : Bool) : Prop where
  start : k ≤ j
  call : Call pin s i j
  number : nr s j = scalar wr
  endpoint : Endpoint s i j p wr
  role : i = owner p wr
  tree : UserState.Tree (s j).cpu.external i
  backing : UserRun.SlotBacked (s j).cpu.external i

structure AttemptEntry (s : TraceStates) (i : Slot) (j u : Nat) (p : Rings.Pipe) : Prop where
  before : j < u
  args : Arguments s j (view (s u))
  pre : Frame (UserState.Reads i) (s j).cpu.external (s u).cpu.external
  boot : Transport.bootPipe link s u p.val
  identity : pid s u i = pid s j i

structure AttemptReturn (s : TraceStates) (i : Slot) (r l : Nat) : Prop where
  done : r ≤ l
  post : Frame (UserState.Reads i) (s r).cpu.external (s l).cpu.external
  retained : (s l).cpu.GPR[0] = (s r).cpu.GPR[0]

structure AttemptPrefix (s : TraceStates) (k : Nat) (i : Slot) (j u r : Nat)
    (p : Rings.Pipe) (wr : Bool) : Prop where
  origin : ∀ t, u ≤ t → t < r → ∀ v xs, Commit s k t p v xs →
    v = wr ∧ Issuer pin s k t p v xs i j
  once : ∀ t, u ≤ t → t < r → ∀ v, u ≤ v → v < r → ∀ xs ys,
    Commit s k t p wr xs → Commit s k v p wr ys → t = v

variable {s : TraceStates} {k j u r l : Nat} {p : Rings.Pipe} {i : Slot} {wr : Bool}

def AttemptResult (s : TraceStates) (k : Nat) (i : Slot) (j u r l : Nat)
    (p : Rings.Pipe) (wr : Bool) : Prop :=
  PipeResult (who s k) pin s k i j l p wr ∨
  NoTransfer s i j l p wr ∧ Unchanged i (s j) (s l) ∧
    ∀ t, u ≤ t → t < r → ∀ xs, ¬ Commit s k t p wr xs

theorem AttemptResult.finish (out : AttemptResult s k i j u r l p wr)
    (only : ∀ t < l, ∀ xs, Commit s k t p wr xs → who s k t = (i,j) → u ≤ t ∧ t < r) :
    PipeResult (who s k) pin s k i j l p wr := by
  rcases out with success | ⟨error,same,none⟩
  · exact success
  refine .inl ⟨error,same,?_⟩
  intro t lt xs event owned
  obtain ⟨lo,hi⟩ := only t lt xs event owned
  exact none t lo hi xs event

end Kernel.Proofs.Direct.ProcessPipeCall
