import Harness.Proofs.Controller.UtfCount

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

theorem reserve (h : Site utfCode s 0xa43) (r : Scan s (ys ++ rest))
    (len : gpr s 2 = word ys.length) :
    ∃ t, Compiled.Cursor utfCode s t 0xa4b ∧ Fixed s t ∧ gpr t 0 = 1 ∧
      gpr t 7 = gpr s 7 ∧ gpr t 9 = gpr s 9 ∧
      dword t 2 = word32 ys.length ∧ dword t 8 = word32 rest.length ∧ gpr t 1 = gpr s 1 := by
  have small := r.size
  rw [List.length_append] at small
  obtain ⟨a,pa,ea⟩ := ata43 (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := ata46 pa
  obtain ⟨t,pt,et⟩ := ata49 pb
  have m : dword a 8 = word32 (ys.length + rest.length) := by
    rw [dword,ea,r.len,List.length_append]
    change ((word32 (ys.length+rest.length)).setWidth 64).setWidth 32 = _
    rw [widen32 small,shrink32 small]
  have k : dword a 2 = word32 ys.length := by
    rw [dword,ea]
    change (gpr s 2).setWidth 32 = _
    rw [len,shrink32 (by omega)]
  rw [fb,m,k,natWord32 small,natWord32 (by omega),decide_eq_false (by omega)] at pt
  refine ⟨t,pt,(((Fixed.refl s).write ea).write eb).same et,?_,?_,?_,?_,?_,?_⟩
  · rw [et,eb,ea]; exact r.acc
  · rw [et,eb,ea]; rfl
  · rw [et,eb,ea]; rfl
  · rw [dword,et,eb]; exact k
  · rw [dword,et,eb,m,k,lower (by omega) (by omega),Nat.add_sub_cancel_left]
    change ((word32 rest.length).setWidth 64).setWidth 32 = _
    rw [widen32 (by omega),shrink32 (by omega)]
  · rw [et,eb,ea]; rfl

structure Pending (s : X86.State σ) (ys rest : Bytes) : Prop where
  acc : gpr s 0 = 1
  src : ByteSource s (gpr s 7) (ys ++ rest)
  left : dword s 2 = word32 ys.length
  fit : ys.length < 2^32
  count : dword s 8 = word32 rest.length
  bound : rest.length < 2^32

theorem pending (h : Site utfCode s 0xa27) (q : Scalar ch y₀ ys)
    (r : Scan s ((y₀ :: ys) ++ rest)) (lead : gpr s 9 = ch.toBitVec.setWidth 64) :
    ∃ t, Compiled.Cursor utfCode s t 0xa4b ∧ Fixed s t ∧
      Pending t (y₀ :: ys) rest ∧ dword t 9 = word32 ch.toNat := by
  obtain ⟨a,pa,ea⟩ := gate h ⟨q.low,q.high⟩ lead
  have scan : Scan a ((y₀ :: ys) ++ rest) := r.move pa.mem
    (by rw [ea]; rfl) (by unfold dword; rw [ea]; rfl) (by rw [ea]; rfl)
  obtain ⟨b,pb,fb,rb,x,l,_⟩ := count pa.toSite scan (ch := ch) (by rw [ea]; exact lead)
  rw [← q.count] at l
  obtain ⟨t,pt,ft,ax,ptr,reg,left,n,_⟩ := reserve pb.toSite rb l
  have small := r.size
  rw [List.length_append] at small
  refine ⟨t,(pa.join pb).join pt,(((Fixed.refl s).write ea).then fb).then ft,
    ⟨ax,?_,left,by omega,n,by omega⟩,?_⟩
  · rw [ptr]; exact sameBytes rb.src pt.mem
  · rw [dword,reg,x,byte32]

end UTF8

end JobChannel.Controller
