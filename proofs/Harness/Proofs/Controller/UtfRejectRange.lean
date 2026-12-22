import Harness.Proofs.Controller.UtfReject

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

theorem wrongad5 (p : TestAt s a 0xad5)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (flag : octet s 1 = 1)
    (bad : y₀.toNat < 0xa0) : Reject s := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := atad5 p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := atad8 pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_true bad] at pt
  have eq := et.trans (eb.trans p.same)
  exact (rejectFlag pt.toSite (by rw [octet,eq]; exact flag)).before pt ((Fixed.refl s).same eq)

theorem wronga66 (p : TestAt s a 0xa66)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (flag : octet s 1 = 1)
    (bad : ¬ y₀.toNat ≤ 0x9f) : Reject s := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := ata66 p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := ata69 pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_false bad] at pt
  have eq := et.trans (eb.trans p.same)
  exact (rejectFlag pt.toSite (by rw [octet,eq]; exact flag)).before pt ((Fixed.refl s).same eq)

theorem wronga88 (p : TestAt s a 0xa88)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (flag : octet s 1 = 1)
    (bad : y₀.toNat < 0x90) : Reject s := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := ata88 p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := ata8b pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_true bad] at pt
  have eq := et.trans (eb.trans p.same)
  exact (rejectFlag pt.toSite (by rw [octet,eq]; exact flag)).before pt ((Fixed.refl s).same eq)

theorem wronga9a (p : TestAt s a 0xa9a)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (flag : octet s 1 = 1)
    (bad : ¬ y₀.toNat ≤ 0x8f) : Reject s := by
  have bytes := p.bytes src
  obtain ⟨b,pb,eb,fb⟩ := ata9a p.point (readAt bytes)
  obtain ⟨t,pt,et⟩ := ata9d pb
  rw [fb,firstByte bytes,show y₀.toBitVec.toNat = y₀.toNat from rfl,decide_eq_false bad] at pt
  have eq := et.trans (eb.trans p.same)
  exact (rejectFlag pt.toSite (by rw [octet,eq]; exact flag)).before pt ((Fixed.refl s).same eq)

theorem guardsOrReject (p : Site utfCode s 0xa4b) (lead : dword s 9 = word32 ch.toNat)
    (src : ByteSource s (gpr s 7) (y₀ :: raw)) (flag : octet s 1 = 1) :
    Guards ch y₀ ∨ Reject s := by
  obtain ⟨a,pa⟩ := choose p lead
  by_cases low : ch.toNat ≤ 239
  · rw [ite_eq_left low] at pa
    obtain ⟨b,pb⟩ := guarda54 pa lead
    by_cases e : ch.toNat = 0xe0
    · rw [ite_eq_left e] at pb
      by_cases good : 0xa0 ≤ y₀.toNat
      · left; constructor <;> omega
      exact .inr (wrongad5 pb src flag (by omega))
    rw [ite_eq_right e] at pb
    obtain ⟨c,pc⟩ := guarda5d pb lead
    by_cases d : ch.toNat = 0xed
    · rw [ite_eq_left d] at pc
      by_cases good : y₀.toNat < 0xa0
      · left; constructor <;> omega
      exact .inr (wronga66 pc src flag (by omega))
    left; constructor <;> omega
  rw [ite_eq_right low] at pa
  obtain ⟨b,pb⟩ := guarda7f pa lead
  by_cases e : ch.toNat = 0xf0
  · rw [ite_eq_left e] at pb
    by_cases good : 0x90 ≤ y₀.toNat
    · left; constructor <;> omega
    exact .inr (wronga88 pb src flag (by omega))
  rw [ite_eq_right e] at pb
  obtain ⟨c,pc⟩ := guarda91 pb lead
  by_cases d : ch.toNat = 0xf4
  · rw [ite_eq_left d] at pc
    by_cases good : y₀.toNat < 0x90
    · left; constructor <;> omega
    exact .inr (wronga9a pc src flag (by omega))
  left; constructor <;> omega

end UTF8

end JobChannel.Controller
