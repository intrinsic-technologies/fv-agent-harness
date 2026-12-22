import Harness.Proofs.ServiceDecodeNumberPoint

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
open _root_.JobChannel.Harness
open Provider (digitByte)
variable {xs ys zs ds : Bytes} {n k : Nat} {neg nz frac : Bool} {c : UInt8}
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsArgs (slotSP)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v w : X86.State σ} {i j pc next a stop : Nat} {b : UInt8} {z : Word}
variable [Separate σ]

omit [Bindings] in
theorem digitTest (b : UInt8) :
    decide ((b.toBitVec + 0xd0).toNat ≤ 9) = digitByte b := by
  have h : ∀ b : UInt8, decide ((b.toBitVec + 0xd0).toNat ≤ 9) = digitByte b := by decide
  exact h b

omit [Bindings] in
theorem plusZero (z : Word) : z + 0 = z := BitVec.add_zero z

def Preserved (r : Reg) :=
  r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9 ∨ r = 11 ∨ r = 14 ∨ r = 15

variable {pos temp : Reg} {p1 p2 p3 p4 p5 p6 p7 p8 : Nat}

def Fixed (u v : X86.State σ) (pos temp : Reg) :=
  ∀ r, r ≠ pos → r ≠ temp → gpr v r = gpr u r

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [Separate σ] in
theorem Fixed.stable (h : Fixed u v pos temp)
    (free : pos ≠ temp ∧ ¬ Preserved pos ∧ ¬ Preserved temp) : Stable u v := by
  intro r hr
  exact h r (fun eq => free.2.1 (eq ▸ (show Preserved r from hr)))
    (fun eq => free.2.2 (eq ▸ (show Preserved r from hr)))

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Number
