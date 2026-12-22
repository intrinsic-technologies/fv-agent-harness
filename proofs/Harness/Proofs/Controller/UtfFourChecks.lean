import Harness.Proofs.Controller.UtfRange
import Harness.Proofs.Controller.UtfFourSites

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

theorem guarda7f (p : TestAt s a 0xa7f)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xf0 then 0xa88 else 0xa91) := by
  obtain ⟨b,pb,eb,fb⟩ := ata7f p.point
  obtain ⟨t,pt,et⟩ := ata86 pb
  have bit : (dword a 9 == 0xf0) = decide (ch.toNat = 0xf0) := by
    rw [p.lead lead]; exact tag ch 0xf0 (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xf0
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

theorem guarda88 (p : TestAt s a 0xa88)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (valid : y₀.toNat ≥ 0x90) :
    ∃ t, TestAt s t 0xa91 := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := ata88 p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := ata8b pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_false (Nat.not_lt.mpr valid)] at pt
  exact ⟨t,pt,et.trans (eb.trans p.same)⟩

theorem guarda91 (p : TestAt s a 0xa91)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xf4 then 0xa9a else 0xaa3) := by
  obtain ⟨b,pb,eb,fb⟩ := ata91 p.point
  obtain ⟨t,pt,et⟩ := ata98 pb
  have bit : (dword a 9 == 0xf4) = decide (ch.toNat = 0xf4) := by
    rw [p.lead lead]; exact tag ch 0xf4 (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xf4
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

theorem guarda9a (p : TestAt s a 0xa9a)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (valid : y₀.toNat ≤ 0x8f) :
    ∃ t, TestAt s t 0xaa3 := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := ata9a p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := ata9d pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_true valid] at pt
  exact ⟨t,pt,et.trans (eb.trans p.same)⟩

end UTF8

end JobChannel.Controller
