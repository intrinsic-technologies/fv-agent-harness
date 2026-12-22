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

omit [Bindings] in
theorem widthBounds (ch : UInt8) : 0 < widthAfter ch ∧ widthAfter ch ≤ 3 := by
  unfold widthAfter
  split <;> try split
  all_goals decide

omit [Bindings] in
theorem enoughBytes (ok : widthAfter ch ≤ raw.length) :
    ∃ y ys rest, raw = (y :: ys) ++ rest ∧ (y :: ys).length = widthAfter ch := by
  have len := List.length_take_of_le ok
  obtain ⟨y,ys,eq⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < (raw.take (widthAfter ch)).length from
      len.symm ▸ (widthBounds ch).1))
  exact ⟨y,ys,raw.drop (widthAfter ch),by rw [← eq,List.take_append_drop],eq ▸ len⟩

theorem truncated (p : Site utfCode s 0xa43) (r : Scan s raw)
    (len : gpr s 2 = word (widthAfter ch)) (flag : octet s 1 = 1)
    (short : raw.length < widthAfter ch) : Reject s := by
  obtain ⟨a,pa,ea⟩ := ata43 (Compiled.start p)
  obtain ⟨b,pb,eb,fb⟩ := ata46 pa
  obtain ⟨t,pt,et⟩ := ata49 pb
  have small : widthAfter ch < 2^32 := Nat.lt_of_le_of_lt (widthBounds ch).2 (by decide)
  have m : dword a 8 = word32 raw.length := by
    rw [dword,ea,r.len]; exact low32 _
  have k : dword a 2 = word32 (widthAfter ch) := by
    rw [dword,ea]
    change (gpr s 2).setWidth 32 = _
    rw [len,shrink32 small]
  rw [fb,m,k,natWord32 r.size,natWord32 small,decide_eq_true short] at pt
  have bad := rejectFlag pt.toSite (by rw [octet,et,eb,ea]; exact flag)
  exact bad.before pt ((((Fixed.refl s).write ea).write eb).same et)

theorem afterWidth (p : Site utfCode s 0xa43) (r : Scan s raw)
    (x : gpr s 9 = ch.toBitVec.setWidth 64) (len : gpr s 2 = word (widthAfter ch))
    (flag : octet s 1 = 1) (safe : ¬ Reject s) :
    ∃ y ys rest, ∃ t : X86.State σ, raw = (y :: ys) ++ rest ∧ (y :: ys).length = widthAfter ch ∧
      Site utfCode t 0xa4b ∧ Pending t (y :: ys) rest ∧
      dword t 9 = word32 ch.toNat ∧ octet t 1 = 1 ∧ ¬ Reject t := by
  have enough := Nat.le_of_not_gt (fun short => safe (truncated p r len flag short))
  obtain ⟨y,ys,rest,eq,size⟩ := enoughBytes enough
  subst raw
  rw [← size] at len
  obtain ⟨t,pt,ft,ax,ptr,reg,left,n,mark⟩ := reserve p r len
  have small := r.size
  rw [List.length_append] at small
  exact ⟨y,ys,rest,t,rfl,size,pt.toSite,
    ⟨ax,by rw [ptr]; exact sameBytes r.src pt.mem,left,by omega,n,by omega⟩,
    by rw [dword,reg,x,byte32],by rw [octet,mark]; exact flag,fun bad => safe (bad.before pt ft)⟩

end UTF8

end JobChannel.Controller
