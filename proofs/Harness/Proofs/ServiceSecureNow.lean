import Harness.Proofs.ServiceSecureFinish
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable {lo hi : Nat} {x : Word}

theorem loadBelow (ch : Binary.Change s t lo hi) (fit : x.toNat + n/8 ≤ lo)
    (small : lo ≤ 2^64) : memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  unfold memByte
  rw [ch.other]
  left
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem loadAbove (ch : Binary.Change s t lo hi) (fit : hi ≤ x.toNat)
    (small : x.toNat+n/8 ≤ 2^64) : memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro i lt
  unfold memByte
  rw [ch.other]
  right
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

variable [StackModel σ] [Separate σ] {value : Clock.Reading} {ra : Word}

def MonotonicSample (env : Environment σ) (s t : X86.State σ) (value : Clock.Reading) : Prop :=
  ∃ a b, Mixed env s t [.syscall a b] ∧ Clock.Response a b value ∧
    At a 0x279 ∧ gpr a 0 = 32 ∧ gpr a 7 = 1

structure Clocked (env : Environment σ) (s t : X86.State σ) (pc : Nat)
    (ra : Word) (value : Clock.Reading) : Prop where
  atBody : Point t pc 6 [gpr s 5,ra]
  path : ∃ a b, Mixed env s t [.syscall a b]
  change : Binary.Change s t ((stackPtr s).toNat-56) (stackPtr s).toNat
  sp : stackPtr t + 8 = stackPtr s
  saved : ∀ j ∈ preserved, j ≠ 5 → gpr t j = gpr s j
  valueIn : gpr t 0 = value.ns
  sample : MonotonicSample env s t value

end JobChannel.HTTPS.Agent.ServiceElf.Secure
