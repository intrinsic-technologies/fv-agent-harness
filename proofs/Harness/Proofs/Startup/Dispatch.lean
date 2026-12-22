import Harness.Proofs.Startup.Topology
import X86Proofs.Instructions.Test.Generated.RR.Triple

set_option autoImplicit false
namespace JobChannel.Gate
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Startup

def callee (p : BitVec 64) (d : BitVec 32) := branchTarget p 5 (d.signExtend 64)
def allowPc (p : BitVec 64) := p+5+2+2
def denyPc (p : BitVec 64) := allowPc p + 11
def eacces : BitVec 64 := 0xfffffffffffffff3

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem Steps.append {s u t : X86.State σ} {n m : Nat} (a : Steps s u n) (b : Steps u t m) :
    Steps s t (m+n) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

variable [MemoryModel σ] [DataModel σ]

def decision (s : X86.State σ) (mode : Topology := .broker) : Bool :=
  mode.permits (gpr s 7).toNat (gpr s 6).toNat (gpr s 2).toNat (gpr s 1).toNat

structure Checked (p : BitVec 64) (s t : X86.State σ) (mode : Topology := .broker) : Prop where
  result : (decision s mode = true → t.RIP = allowPc p ∧ gpr t 0 = 1) ∧
    (decision s mode = false → t.RIP = denyPc p + 7#64 ∧ gpr t 0 = eacces)
  other : ∀ i, i ≠ 0 → gpr t i = gpr s i
  memory : t.external = memStore s.external (pushAddr s) (p+5)

variable [StackModel σ]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] in
theorem Checked.network {mode : Topology} {p : BitVec 64} {s t : X86.State σ} (h : Checked p s t mode)
    (net : (gpr s 6).toNat = 33 ∨ (gpr s 6).toNat = 34 ∨ (gpr s 6).toNat = 35) :
    ((gpr s 7).toNat = 0 → t.RIP = allowPc p ∧ gpr t 0 = 1) ∧
    ((gpr s 7).toNat ≠ 0 → t.RIP = denyPc p + 7#64 ∧ gpr t 0 = eacces) := by
  have ok : decision s mode = true ↔ (gpr s 7).toNat = 0 := by
    unfold decision
    exact mode.network _ _ _ _ net
  refine ⟨fun eq => h.result.1 (ok.mpr eq),fun ne => h.result.2 ?_⟩
  exact Bool.eq_false_iff.mpr (fun eq => ne (ok.mp eq))

end JobChannel.Gate
