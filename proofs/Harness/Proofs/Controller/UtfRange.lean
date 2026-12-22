import Harness.Proofs.Controller.UtfState
import Harness.Proofs.Controller.UtfCountSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace UTF8
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ch y₀ b₀ : UInt8} {ys rest tail : Bytes}

structure TestAt (s t : X86.State σ) (i : Nat) : Prop where
  point : Compiled.Cursor utfCode s t i
  same : gpr t = gpr s

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem tag (ch : UInt8) (n : Nat) (lt : n < 2^32) :
    (word32 ch.toNat == word32 n) = decide (ch.toNat = n) := by
  have := ch.toNat_lt
  by_cases eq : ch.toNat = n
  · simp [eq]
  · have ne : word32 ch.toNat ≠ word32 n := by
      intro e
      have h := congrArg BitVec.toNat e
      rw [natWord32 (by omega),natWord32 lt] at h
      exact eq h
    rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false eq]

omit [DataModel σ] in
theorem TestAt.lead (p : TestAt s t i) (e : dword s 9 = word32 ch.toNat) :
    dword t 9 = word32 ch.toNat := by rw [dword,p.same]; exact e

theorem TestAt.bytes (p : TestAt s t i) (src : ByteSource s (gpr s 7) raw) :
    ByteSource t (gpr t 7) raw := by
  rw [p.same]; exact sameBytes src p.point.mem

theorem choose (h : Site utfCode s 0xa4b) (e : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat ≤ 239 then 0xa54 else 0xa7f) := by
  obtain ⟨a,pa,ea,fa⟩ := ata4b (Compiled.start h)
  obtain ⟨t,pt,et⟩ := ata52 pa
  have := ch.toNat_lt
  have val := natWord32 (i := ch.toNat) (by omega)
  rw [fa,e,BitVec.toInt_eq_toNat_of_lt (by omega),val] at pt
  refine ⟨t,?_,et.trans ea⟩
  by_cases small : ch.toNat ≤ 239
  · rw [decide_eq_true (by omega)] at pt
    rw [ite_eq_left small]; exact pt
  · rw [decide_eq_false (by omega)] at pt
    rw [ite_eq_right small]; exact pt

end UTF8

end JobChannel.Controller
