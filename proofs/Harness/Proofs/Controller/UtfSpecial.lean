import Harness.Proofs.Controller.UtfReserve
import Harness.Proofs.Controller.UtfThreeChecks
import Harness.Proofs.Controller.UtfFourChecks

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

structure Guards (x y : UInt8) : Prop where
  shortest3 : x.toNat = 0xe0 → 0xa0 ≤ y.toNat
  scalar3 : x.toNat = 0xed → y.toNat < 0xa0
  shortest4 : x.toNat = 0xf0 → 0x90 ≤ y.toNat
  scalar4 : x.toNat = 0xf4 → y.toNat < 0x90

variable [StackModel σ]

private theorem three (p : TestAt s a 0xa54)
    (q : Guards ch y₀) (lead : dword s 9 = word32 ch.toNat)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) : ∃ t, TestAt s t 0xaa3 := by
  obtain ⟨b,h⟩ := guarda54 p lead
  have atD : ∃ d, TestAt s d 0xa5d := by
    by_cases e : ch.toNat = 0xe0
    · rw [ite_eq_left e] at h
      obtain ⟨c,hc⟩ := guardad5 h src (q.shortest3 e)
      obtain ⟨d,hd⟩ := guardade hc lead
      rw [ite_eq_right (by omega)] at hd
      obtain ⟨t,ht⟩ := guardae7 hd lead
      rw [ite_eq_right (by omega)] at ht
      exact ⟨t,ht⟩
    · rw [ite_eq_right e] at h
      exact ⟨b,h⟩
  obtain ⟨c,hc⟩ := atD
  obtain ⟨d,hd⟩ := guarda5d hc lead
  by_cases e : ch.toNat = 0xed
  · rw [ite_eq_left e] at hd
    obtain ⟨f,hf⟩ := guarda66 hd src (Nat.le_of_lt_succ (q.scalar3 e))
    obtain ⟨g,hg⟩ := guarda6b hf lead
    rw [ite_eq_right (by omega)] at hg
    obtain ⟨k,hk⟩ := guarda74 hg lead
    rw [ite_eq_right (by omega)] at hk
    obtain ⟨t,ht,et⟩ := ata7d hk.point
    exact ⟨t,ht,et.trans hk.same⟩
  · rw [ite_eq_right e] at hd
    exact ⟨d,hd⟩

omit [StackModel σ] in
private theorem four (p : TestAt s a 0xa7f)
    (q : Guards ch y₀) (lead : dword s 9 = word32 ch.toNat)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) : ∃ t, TestAt s t 0xaa3 := by
  obtain ⟨b,h⟩ := guarda7f p lead
  have atF : ∃ d, TestAt s d 0xa91 := by
    by_cases e : ch.toNat = 0xf0
    · rw [ite_eq_left e] at h
      exact guarda88 h src (q.shortest4 e)
    · rw [ite_eq_right e] at h
      exact ⟨b,h⟩
  obtain ⟨c,hc⟩ := atF
  obtain ⟨d,hd⟩ := guarda91 hc lead
  by_cases e : ch.toNat = 0xf4
  · rw [ite_eq_left e] at hd
    exact guarda9a hd src (Nat.le_of_lt_succ (q.scalar4 e))
  · rw [ite_eq_right e] at hd
    exact ⟨d,hd⟩

theorem special (h : Site utfCode s 0xa4b) (q : Guards ch y₀)
    (r : Pending s (y₀ :: ys) rest) (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, Compiled.Cursor utfCode s t 0xaa3 ∧ Fixed s t ∧ Pending t (y₀ :: ys) rest := by
  obtain ⟨a,p⟩ := choose h lead
  have bytes : ByteSource s (gpr s 7) (y₀ :: (ys ++ rest)) := r.src
  have pass : ∃ t, TestAt s t 0xaa3 := by
    split at p
    · exact three p q lead bytes
    · exact four p q lead bytes
  obtain ⟨t,pt⟩ := pass
  refine ⟨t,pt.point,(Fixed.refl s).same pt.same,?_,pt.bytes r.src,?_,r.fit,?_,r.bound⟩
  · rw [pt.same]; exact r.acc
  · rw [dword,pt.same]; exact r.left
  · rw [dword,pt.same]; exact r.count

end UTF8

end JobChannel.Controller
