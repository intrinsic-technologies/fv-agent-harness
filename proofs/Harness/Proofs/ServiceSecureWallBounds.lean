import Harness.Proofs.ServiceSecureWallStack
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

namespace Wall

abbrev bad : Word := 0xffffffffffffffff

def checked (sec nsec : Word) := if sec.toNat < 1735689600 then bad else
  if !(decide (sec.toNat < 4102444800)) then bad else
  if nsec.toNat < 1000000000 then sec else bad

omit [Bindings] in
theorem mask (x : Word) (c : Bool) :
    ((0 : Word) - (0 + BitVec.ofNat 64 c.toNat)) ||| x = if c then bad else x := by
  cases c
  · exact BitVec.zero_or
  · exact BitVec.allOnes_or

omit [Bindings] trans event in
theorem sampled {value : Clock.Reading} (q : Clock.Sampled a s value) :
    (if decide (gpr s 0 ≠ 0) then bad else
      checked (memLoad s.external a 64) (memLoad s.external (a+8) 64)) = seconds value := by
  cases value with
  | error =>
    have ne : gpr s 0 ≠ 0 := by
      intro h
      change (gpr s 0).msb = true at q
      rw [h] at q
      contradiction
    rw [decide_eq_true ne]; rfl
  | sample sec nsec =>
    obtain ⟨z,x,y⟩ := q
    rw [z,x,y,checked,seconds]
    simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,
      Bool.not_eq_true',decide_eq_false_iff_not]
    repeat' first | rfl | omega | split

end Wall
end JobChannel.HTTPS.Agent.ServiceElf.Secure
