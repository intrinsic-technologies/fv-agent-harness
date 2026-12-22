import Harness.Proofs.Controller.UtfRange
import Harness.Proofs.Controller.UtfThreeSites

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

theorem guarda54 (p : TestAt s a 0xa54)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xe0 then 0xad5 else 0xa5d) := by
  obtain ⟨b,pb,eb,fb⟩ := ata54 p.point
  obtain ⟨t,pt,et⟩ := ata5b pb
  have bit : (dword a 9 == 0xe0) = decide (ch.toNat = 0xe0) := by
    rw [p.lead lead]; exact tag ch 0xe0 (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xe0
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

theorem guarda5d (p : TestAt s a 0xa5d)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xed then 0xa66 else 0xaa3) := by
  obtain ⟨b,pb,eb,fb⟩ := ata5d p.point
  obtain ⟨t,pt,et⟩ := ata64 pb
  have bit : (dword a 9 == 0xed) = decide (ch.toNat = 0xed) := by
    rw [p.lead lead]; exact tag ch 0xed (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xed
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

theorem guarda66 (p : TestAt s a 0xa66)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (valid : y₀.toNat ≤ 0x9f) :
    ∃ t, TestAt s t 0xa6b := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := ata66 p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := ata69 pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_true valid] at pt
  exact ⟨t,pt,et.trans (eb.trans p.same)⟩

theorem guarda6b (p : TestAt s a 0xa6b)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xf4 then 0xa9a else 0xa74) := by
  obtain ⟨b,pb,eb,fb⟩ := ata6b p.point
  obtain ⟨t,pt,et⟩ := ata72 pb
  have bit : (dword a 9 == 0xf4) = decide (ch.toNat = 0xf4) := by
    rw [p.lead lead]; exact tag ch 0xf4 (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xf4
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

theorem guarda74 (p : TestAt s a 0xa74)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xf0 then 0xa88 else 0xa7d) := by
  obtain ⟨b,pb,eb,fb⟩ := ata74 p.point
  obtain ⟨t,pt,et⟩ := ata7b pb
  have bit : (dword a 9 == 0xf0) = decide (ch.toNat = 0xf0) := by
    rw [p.lead lead]; exact tag ch 0xf0 (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xf0
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

theorem guardad5 (p : TestAt s a 0xad5)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (valid : y₀.toNat ≥ 0xa0) :
    ∃ t, TestAt s t 0xade := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := atad5 p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := atad8 pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_false (Nat.not_lt.mpr valid)] at pt
  exact ⟨t,pt,et.trans (eb.trans p.same)⟩

theorem guardade (p : TestAt s a 0xade)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xf4 then 0xa9a else 0xae7) := by
  obtain ⟨b,pb,eb,fb⟩ := atade p.point
  obtain ⟨t,pt,et⟩ := atae5 pb
  have bit : (dword a 9 == 0xf4) = decide (ch.toNat = 0xf4) := by
    rw [p.lead lead]; exact tag ch 0xf4 (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xf4
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

theorem guardae7 (p : TestAt s a 0xae7)
    (lead : dword s 9 = word32 ch.toNat) :
    ∃ t, TestAt s t (if ch.toNat = 0xf0 then 0xaf4 else 0xa5d) := by
  obtain ⟨b,pb,eb,fb⟩ := atae7 p.point
  obtain ⟨t,pt,et⟩ := ataee pb
  have bit : (dword a 9 == 0xf0) = decide (ch.toNat = 0xf0) := by
    rw [p.lead lead]; exact tag ch 0xf0 (by decide)
  rw [fb,bit] at pt
  refine ⟨t,?_,et.trans (eb.trans p.same)⟩
  by_cases hit : ch.toNat = 0xf0
  · rw [decide_eq_true hit] at pt
    rw [ite_eq_left hit]; exact pt
  · rw [decide_eq_false hit] at pt
    rw [ite_eq_right hit]; exact pt

end UTF8

end JobChannel.Controller
