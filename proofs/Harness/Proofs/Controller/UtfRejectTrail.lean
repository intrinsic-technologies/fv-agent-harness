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
theorem badBits (h : ¬ Continuation ch) : (ch.toBitVec &&& 0xc0) ≠ 0x80 := by
  have all : ∀ i : Fin 256, ((UInt8.ofNat i.val).toBitVec &&& 0xc0) = 0x80 →
      128 ≤ i.val ∧ i.val < 192 := by decide
  have bound := all ⟨ch.toNat,ch.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at bound
  exact fun eq => h (bound eq)

variable [StackModel σ]

theorem wrongBits (p : Site utfCode s 0xac0) (bad : octet s 1 ≠ 0x80) : Reject s := by
  obtain ⟨a,pa,ea,fa⟩ := atac0 (Compiled.start p)
  obtain ⟨b,pb,eb,fb⟩ := atac3 pa
  obtain ⟨c,pc,ec⟩ := atac6 pb
  have one : cond a 5 = true := by rw [fa,beq_eq_false_iff_ne.mpr bad]; rfl
  rw [fb,one] at pc
  rw [one] at eb
  obtain ⟨d,pd,ed⟩ := atacd pc
  obtain ⟨t,pt,et⟩ := atad0 pd
  have flag : octet t 1 = 1 := by rw [octet,et,ed,ec,eb]; exact narrow _ _
  exact (rejectFlag pt.toSite flag).before pt
    ((((((Fixed.refl s).same ea).write eb).same ec).write ed).same et)

theorem rejectTrail (p : Site utfCode s 0xab0) (h : Trail s ch ys rest)
    (bad : ¬ ∀ b ∈ ch :: ys, Continuation b) : Reject s := by
  induction ys generalizing s ch with
  | nil =>
    obtain ⟨a,pa,fa,_,bits⟩ := trailByte p h
    have wrong : ¬ Continuation ch := by simpa using bad
    exact (wrongBits pa.toSite (by rw [bits]; exact badBits wrong)).before pa fa
  | cons y zs ih =>
    by_cases good : Continuation ch
    · obtain ⟨a,pa,fa,r,bits⟩ := inspectTrail p h good
      obtain ⟨b,pb,fb,q,_⟩ := repeatTest pa.toSite r bits
      rw [ite_eq_right (by simp)] at pb
      have left := q.left
      rw [List.length_cons,decrease] at left
      have fit := q.fit
      rw [List.length_cons] at fit
      have step : Trail b y zs rest := ⟨q.acc,q.src,left,by omega,q.count,q.bound⟩
      have more := ih pb.toSite step (fun ok => bad (List.forall_mem_cons.mpr ⟨good,ok⟩))
      exact more.before (pa.join pb) (fa.then fb)
    · obtain ⟨a,pa,fa,_,bits⟩ := trailByte p h
      exact (wrongBits pa.toSite (by rw [bits]; exact badBits good)).before pa fa

end UTF8

end JobChannel.Controller
