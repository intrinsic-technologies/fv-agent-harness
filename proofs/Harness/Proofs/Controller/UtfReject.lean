import Harness.Proofs.Controller.UtfLoop
import Harness.Spec.Controller.UtfDecode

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

def Reject (s : X86.State σ) : Prop :=
  ∃ t, Compiled.Cursor utfCode s t 0xaf8 ∧ Fixed s t ∧ gpr t 0 = 0

omit [DataModel σ] in
theorem Reject.before (h : Reject t) (p : Compiled.Cursor utfCode s t i) (f : Fixed s t) : Reject s := by
  obtain ⟨u,pu,k,e⟩ := h
  exact ⟨u,p.join pu,f.then k,e⟩

theorem rejectFlag (p : Site utfCode s 0xa02) (flag : octet s 1 = 1) : Reject s := by
  obtain ⟨a,pa,ea,fa⟩ := ata02 (Compiled.start p)
  obtain ⟨b,pb,eb⟩ := ata04 pa
  rw [fa,flag] at pb
  obtain ⟨t,pt,et⟩ := ataf6 pb
  rw [BitVec.xor_self] at et
  exact ⟨t,pt,(((Fixed.refl s).same ea).same eb).write et,by rw [et]; rfl⟩

theorem rejectNull (p : Site utfCode s 0xa0a) (r : Scan s (0 :: raw)) : Reject s := by
  obtain ⟨u,pu,fu,_,x,flag⟩ := fetchByte p r
  obtain ⟨a,pa,ea,fa⟩ := ata1d pu
  obtain ⟨b,pb,eb⟩ := ata20 pa
  rw [fa,dword,x] at pb
  exact (rejectFlag pb.toSite (by rw [octet,eb,ea]; exact flag)).before pb ((fu.same ea).same eb)

omit [Bindings] in
private theorem notAllowed (h : ¬(0xc2 ≤ ch.toNat ∧ ch.toNat ≤ 0xf4)) :
    decide (((((ch.toBitVec.setWidth 64 + 11).setWidth 32).setWidth 64).setWidth 8).toNat
      < 0xcd) = true := by
  have size := ch.toNat_lt
  rw [byteWord]
  change decide (((((word ch.toNat + word 11).setWidth 32).setWidth 64).setWidth 8).toNat < 205) = true
  rw [show word ch.toNat + word 11 = word (ch.toNat+11) from (BitVec.ofNat_add ..).symm,
    shrink32 (by omega),widen32 (by omega),BitVec.toNat_setWidth,natWord (by omega)]
  exact decide_eq_true (by omega)

theorem rejectLead (h : Site utfCode s 0xa27) (x : gpr s 9 = ch.toBitVec.setWidth 64)
    (flag : octet s 1 = 1) (bad : ¬(0xc2 ≤ ch.toNat ∧ ch.toNat ≤ 0xf4)) : Reject s := by
  obtain ⟨a,pa,ea⟩ := ata27 (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := ata2b pa
  obtain ⟨t,pt,et⟩ := ata2e pb
  have fail : cond b 2 = true := by
    rw [fb,octet,ea]
    change decide (((((gpr s 9 + 11).setWidth 32).setWidth 64).setWidth 8).toNat < 0xcd) = true
    rw [x,notAllowed bad]
  rw [fail] at pt
  exact (rejectFlag pt.toSite (by rw [octet,et,eb,ea]; exact flag)).before pt
    ((((Fixed.refl s).write ea).same eb).same et)

end UTF8

end JobChannel.Controller
