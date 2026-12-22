import Harness.Proofs.Broker.CopyCode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {l : Part} {q : Nat}

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem Part.bound (l : Part) : 0 < l.count ∧ l.count ≤ 32 := by cases l <;> decide

theorem Part.increment (l : Part) (i : Nat) : l.cursor i + 1 = l.cursor (i+1) := by
  rw [Part.cursor,Part.cursor,bump_add]; rfl

theorem Part.branch (l : Part) (ok : i < l.count) :
    (if !(l.cursor i + 1 == l.cursor l.count) then l.first else l.doneAt) = l.pc (i+1) := by
  have small := l.bound.2
  have eq : (l.cursor (i+1) == l.cursor l.count) = decide (i+1 = l.count) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,Part.cursor,Part.cursor,bump,bump]
    constructor
    · intro h
      have sub := congrArg (fun v => v - l.initial) h
      rw [BitVec.add_comm l.initial,BitVec.add_sub_cancel,
        BitVec.add_comm l.initial,BitVec.add_sub_cancel,← BitVec.toNat_inj,
        BitVec.toNat_ofNat,BitVec.toNat_ofNat] at sub
      omega
    · intro h; rw [h]
  rw [l.increment,eq]
  by_cases last : i+1 = l.count
  · rw [last]; simp [Part.pc]
  · simp [last,Part.pc,show i+1 < l.count by omega]

theorem Part.srcAddr (idx : gpr s 0 = l.cursor i) (r : gpr s l.src = gpr origin l.src) :
    l.fromAddr s = bump (l.source origin) i := by
  have add : gpr s l.src + (gpr s 0 <<< 0) + l.extra = bump (l.source origin) i := by
    simp only [BitVec.shiftLeft_zero,idx,r,Part.cursor,Part.source,bump,BitVec.add_assoc]
    rw [BitVec.add_comm (BitVec.ofNat 64 i)]
  have swap : gpr s 0 + (gpr s l.src <<< 0) + l.extra = bump (l.source origin) i := by
    rw [← add,BitVec.shiftLeft_zero,BitVec.shiftLeft_zero,BitVec.add_comm (gpr s 0)]
  cases l <;> first | exact add | exact swap

theorem Part.dstAddr (idx : gpr s 0 = l.cursor i) (r : gpr s l.dst = gpr origin l.dst) :
    l.toAddr s = bump (l.target origin) i := by
  simp only [Part.toAddr,BitVec.shiftLeft_zero,idx,r,Part.cursor,Part.target,bump,BitVec.add_assoc]
  rw [BitVec.add_comm (BitVec.ofNat 64 i)]

end

end Binary

end JobChannel.Broker.Linked
