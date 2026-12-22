import Harness.Proofs.Controller.UtfLeadSites
import Harness.Proofs.Controller.UtfCountSites
import Harness.Proofs.Controller.UtfState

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

omit [Bindings] in
private theorem allowed (r : 0xc2 ≤ ch.toNat ∧ ch.toNat ≤ 0xf4) :
    decide (((((ch.toBitVec.setWidth 64 + 11).setWidth 32).setWidth 64).setWidth 8).toNat
      < 0xcd) = false := by
  obtain ⟨lo,hi⟩ := r
  rw [byteWord]
  change decide (((((word ch.toNat + word 11).setWidth 32).setWidth 64).setWidth 8).toNat < 205) = false
  rw [show word ch.toNat + word 11 = word (ch.toNat+11) from (BitVec.ofNat_add ..).symm,
    shrink32 (by omega),widen32 (by omega),BitVec.toNat_setWidth,natWord (by omega)]
  exact decide_eq_false (by omega)

theorem gate (h : Site utfCode s 0xa27) (r : 0xc2 ≤ ch.toNat ∧ ch.toNat ≤ 0xf4)
    (lead : gpr s 9 = ch.toBitVec.setWidth 64) :
    ∃ t, Compiled.Cursor utfCode s t 0xa30 ∧ gpr t =
      setReg (gpr s) 2 (((gpr s 9 + 11).setWidth 32).setWidth 64) := by
  obtain ⟨a,pa,ea⟩ := ata27 (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := ata2b pa
  obtain ⟨t,pt,et⟩ := ata2e pb
  have ok : cond b 2 = false := by
    rw [fb,octet,ea]
    change decide (((((gpr s 9 + 11).setWidth 32).setWidth 64).setWidth 8).toNat < 0xcd) = false
    rw [lead,allowed r]
  exact ⟨t,by rw [ok] at pt; exact pt,et.trans (eb.trans ea)⟩

omit [Bindings] in
private theorem width (ch : UInt8) :
    ((if decide (ch.toNat < 224) then (1#32)
      else (((3#32) - (0 + BitVec.ofNat 32 (decide (ch.toNat < 240)).toNat)).setWidth 64).setWidth 32).setWidth 64)
      = word (widthAfter ch) := by
  unfold widthAfter
  by_cases p : ch.toNat < 224
  · rw [decide_eq_true p, ite_eq_left p]; rfl
  by_cases q : ch.toNat < 240
  · rw [decide_eq_false p,decide_eq_true q,ite_eq_right p,ite_eq_left q]; rfl
  · rw [decide_eq_false p,decide_eq_false q,ite_eq_right p,ite_eq_right q]; rfl

theorem count (h : Site utfCode s 0xa30) (r : Scan s raw)
    (x : gpr s 9 = ch.toBitVec.setWidth 64) :
    ∃ t, Compiled.Cursor utfCode s t 0xa43 ∧ Fixed s t ∧ Scan t raw ∧
      gpr t 9 = ch.toBitVec.setWidth 64 ∧ gpr t 2 = word (widthAfter ch) ∧ gpr t 1 = gpr s 1 := by
  obtain ⟨a,pa,ea,fa⟩ := ata30 (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := ata34 pa
  obtain ⟨c,pc,ec⟩ := ata39 pb
  obtain ⟨d,pd,ed,fd⟩ := ata3c pc
  obtain ⟨t,pt,et⟩ := ata40 pd
  have lea : octet c 9 = ch.toBitVec := by
    rw [octet,ec,eb,ea]
    change (gpr s 9).setWidth 8 = _
    rw [x,octet_wide]
  have two : dword d 2 = (((3#32) -
      (0 + BitVec.ofNat 32 (decide (ch.toNat < 240)).toNat)).setWidth 64).setWidth 32 := by
    rw [dword,ed,ec,fb,fa,octet,x,octet_wide,dword,eb]; rfl
  have one : dword d 0 = 1 := by
    rw [dword,ed,ec,eb,ea]
    change (gpr s 0).setWidth 32 = _
    rw [r.acc]; rfl
  refine ⟨t,pt,(((((Fixed.refl s).same ea).write eb).write ec).same ed).write et,
    r.move pt.mem ?_ ?_ ?_,?_,?_,?_⟩
  · rw [et,ed,ec,eb,ea]; rfl
  · unfold dword; rw [et,ed,ec,eb,ea]; rfl
  · rw [et,ed,ec,eb,ea]; rfl
  · rw [et,ed,ec,eb,ea]; exact x
  · rw [et,fd,lea,one,two]; exact width ch
  · rw [et,ed,ec,eb,ea]; rfl

end UTF8

end JobChannel.Controller
