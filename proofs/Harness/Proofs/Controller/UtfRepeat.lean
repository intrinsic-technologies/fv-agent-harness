import Harness.Proofs.Controller.UtfTrail
import Harness.Proofs.Controller.UtfLead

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

theorem repeatTest (p : Site utfCode s 0xac0) (h : Checked s ys rest)
    (bits : octet s 1 = 0x80) :
    ∃ t, Compiled.Cursor utfCode s t (if ys.length < 1 then 0xacd else 0xab0) ∧
      Fixed s t ∧ Checked t ys rest ∧ octet t 1 = 0 := by
  obtain ⟨a,pa,ea,fa⟩ := atac0 (Compiled.start p)
  obtain ⟨b,pb,eb,fb⟩ := atac3 pa
  obtain ⟨c,pc,ec⟩ := atac6 pb
  have zero : cond a 5 = false := by rw [fa,bits]; rfl
  rw [fb,zero] at pc
  rw [zero] at eb
  obtain ⟨d,pd,ed,fd⟩ := atac8 pc
  obtain ⟨t,pt,et⟩ := atacb pd
  have byte : octet c 6 = octet s 6 := by rw [octet,ec,eb,ea]; rfl
  rw [fd,byte,h.more] at pt
  refine ⟨t,?_,(((((Fixed.refl s).same ea).write eb).same ec).same ed).same et,
    ⟨?_,?_,?_,h.fit,?_,?_,h.bound⟩,?_⟩
  · by_cases e : ys.length < 1
    · rw [ite_eq_left e] at pt ⊢
      exact pt
    · rw [ite_eq_right e] at pt ⊢
      exact pt
  · rw [et,ed,ec,eb,ea]; exact h.acc
  · rw [et,ed,ec,eb,ea]; exact sameBytes h.src pt.mem
  · rw [dword,et,ed,ec,eb,ea]; exact h.left
  · rw [octet,et,ed,ec,eb,ea]; exact h.more
  · rw [dword,et,ed,ec,eb,ea]; exact h.count
  · rw [octet,et,ed,ec,eb]; exact narrow 0 _

variable [StackModel σ]

theorem finishTrail (p : Site utfCode s 0xacd) (h : Checked s [] rest)
    (clear : octet s 1 = 0) :
    ∃ t, Compiled.Cursor utfCode s t 0xa0a ∧ Fixed s t ∧ Scan t rest := by
  obtain ⟨a,pa,ea⟩ := atacd (Compiled.start p)
  obtain ⟨b,pb,eb⟩ := atad0 pa
  obtain ⟨t,pt,et⟩ := nextByte pb.toSite (by rw [octet,eb,ea]; exact clear)
  refine ⟨t,pb.join pt,(((Fixed.refl s).write ea).same eb).same et,?_,?_,h.bound,?_⟩
  · rw [et,eb,ea]; exact h.acc
  · rw [dword,et,eb,ea,h.count]
    change ((word32 rest.length).setWidth 64).setWidth 32 = _
    rw [widen32 h.bound,shrink32 h.bound]
  · rw [et,eb,ea]; exact sameBytes h.src (pt.mem.trans pb.mem)

theorem trail (p : Site utfCode s 0xab0) (h : Trail s ch ys rest)
    (valid : ∀ b ∈ ch :: ys, Continuation b) :
    ∃ t, Compiled.Cursor utfCode s t 0xa0a ∧ Fixed s t ∧ Scan t rest := by
  induction ys generalizing s ch with
  | nil =>
    obtain ⟨a,pa,fa,r,bits⟩ := inspectTrail p h (valid _ List.mem_cons_self)
    obtain ⟨b,pb,fb,q,clear⟩ := repeatTest pa.toSite r bits
    obtain ⟨t,pt,ft,out⟩ := finishTrail pb.toSite q clear
    exact ⟨t,(pa.join pb).join pt,(fa.then fb).then ft,out⟩
  | cons y zs ih =>
    obtain ⟨a,pa,fa,r,bits⟩ := inspectTrail p h (valid _ List.mem_cons_self)
    obtain ⟨b,pb,fb,q,_⟩ := repeatTest pa.toSite r bits
    rw [ite_eq_right (by simp)] at pb
    have left := q.left
    rw [List.length_cons,decrease] at left
    have fit := q.fit
    rw [List.length_cons] at fit
    have step : Trail b y zs rest := ⟨q.acc,q.src,left,by omega,q.count,q.bound⟩
    obtain ⟨t,pt,ft,out⟩ := ih pb.toSite step (fun z hz => valid _ (List.mem_cons_of_mem _ hz))
    exact ⟨t,(pa.join pb).join pt,(fa.then fb).then ft,out⟩

end UTF8

end JobChannel.Controller
