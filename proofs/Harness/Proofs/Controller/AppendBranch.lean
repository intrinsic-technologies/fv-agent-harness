import Harness.Proofs.Controller.AppendCheck
import Harness.Proofs.Controller.AppendLoop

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ]

def copyAt (x : Word) (n : Nat) := if x = 0 ∨ n = 0 then 0x4a5 else 0x485

theorem checkSource (p : Site appendCode s 0x47c) (h : Measured origin s x pos n)
    (small : n < 2^32) : ∃ t, Compiled.Cursor appendCode s t (copyAt x n) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,zero⟩ := at47c (Compiled.start p)
  obtain ⟨b,pb,eb⟩ := at47f pa
  rw [zero,h.src] at pb
  by_cases null : x = 0
  · simp only [null,BEq.rfl,↓reduceIte] at pb
    rw [copyAt,ite_eq_left (.inl null)]
    exact ⟨b,pb,eb.trans ea⟩
  have ne : (x == 0) = false := beq_eq_false_iff_ne.mpr null
  rw [ne,ite_eq_right (by decide)] at pb
  obtain ⟨c,pc,ec,empty⟩ := at481 pb
  obtain ⟨d,pd,ed⟩ := at483 pc
  have arg : dword b 6 = word32 n := by rw [dword,eb,ea]; exact h.arg
  have iff : (word32 n == 0) = true ↔ n = 0 := by
    rw [beq_iff_eq,← BitVec.toNat_inj,natWord32 small]
    rfl
  rw [empty,arg] at pd
  rw [copyAt]
  simp only [iff,null,false_or] at pd ⊢
  exact ⟨d,pd,ed.trans (ec.trans (eb.trans ea))⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Measured.same (h : Measured origin s x pos n) (e : gpr t = gpr s) :
    Measured origin t x pos n := by
  exact ⟨h.keep.same e,by rw [e,h.src],by rw [dword,e]; exact h.arg,by rw [e,h.start],
    by rw [e,h.len],by rw [e,h.result]⟩

omit [DataModel σ] in
theorem beginCopy (file : appendCode.found img) (p : Placed img s 0x485)
    (h : Measured origin s x pos n) (positive : 0 < n) :
    ∃ t, Compiled.Cursor appendCode s t 0x490 ∧ Steady origin t ∧ Copy img t x pos n 0 t := by
  obtain ⟨a,pa,ea⟩ := at485 (Compiled.start (p.site file))
  obtain ⟨b,pb,eb⟩ := at487 pa
  obtain ⟨t,pt,et⟩ := at48e pb
  refine ⟨t,pt,((h.keep.write ea).write eb).same et,?_,fun _ _ => rfl,
    by rw [et,eb,ea]; exact h.src,by rw [et,eb]; rfl,by rw [et,eb,ea]; exact h.start,
    by rw [et,eb,ea]; exact h.len,by rw [dword,et,eb,ea]; exact h.arg,?_⟩
  · rw [appendPc,ite_eq_left positive]
    exact p.advance pt
  · rw [et,eb,ea]
    change (dword s 0 ^^^ dword s 0).setWidth 64 = word 0
    simp [word]

end JobChannel.Controller
