import Harness.Proofs.Broker.CopyCode
import Harness.Proofs.Broker.Context
import Harness.Proofs.Broker.TransformNonce
import Harness.Proofs.Broker.TransformLabel
import Harness.Proofs.Broker.TransformBinding
import Harness.Proofs.Broker.TransformStores
import Harness.Proofs.Broker.InitKey
import Harness.Proofs.Broker.InitSuffix
import Harness.Proofs.Broker.InitStores

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {l : Part} {q : Nat}

omit [Bindings] in
theorem narrowLoad (v : BitVec 8) : (v.setWidth 64).setWidth 8 = v := by
  exact (show ∀ b : BitVec 8, (b.setWidth 64).setWidth 8 = b by decide) v

theorem loadPart (h : Cursor l.code origin s l.first) (read : DataReadable s (l.fromAddr s) 1) :
    ∃ t, Cursor l.code origin t l.putAt ∧ Keep s t [l.tmp] ∧
      octet t l.tmp = memLoad s.external (l.fromAddr s) 8 := by
  cases l
  · obtain ⟨t,ht,et⟩ := at26a h read
    refine ⟨t,ht,?_,by rw [octet,et]; exact narrow _ _⟩
    intro r free
    simp only [Part.tmp,List.mem_singleton] at free
    rw [et]
    simp only [setReg,free,↓reduceIte]
  · obtain ⟨t,ht,et⟩ := at27d h read
    refine ⟨t,ht,?_,by rw [octet,et]; exact narrow _ _⟩
    intro r free
    simp only [Part.tmp,List.mem_singleton] at free
    rw [et]
    simp only [setReg,free,↓reduceIte]
  · obtain ⟨t,ht,et⟩ := at297 h read
    refine ⟨t,ht,?_,by rw [octet,et]; exact narrow _ _⟩
    intro r free
    simp only [Part.tmp,List.mem_singleton] at free
    rw [et]
    simp only [setReg,free,↓reduceIte]
  · obtain ⟨t,ht,et⟩ := ateb0 h read
    refine ⟨t,ht,?_,by rw [octet,et]; exact narrowLoad _⟩
    intro r free
    simp only [Part.tmp,List.mem_singleton] at free
    rw [et]
    simp only [setReg,free,↓reduceIte]
  · obtain ⟨t,ht,et⟩ := ated0 h read
    refine ⟨t,ht,?_,by rw [octet,et]; exact narrowLoad _⟩
    intro r free
    simp only [Part.tmp,List.mem_singleton] at free
    rw [et]
    simp only [setReg,free,↓reduceIte]

theorem storePart (h : Site l.code s l.putAt) (write : DataWritable s (l.toAddr s) 1) :
    ∃ t, PutByte s t l.incAt (l.toAddr s) (octet s l.tmp) := by
  cases l
  · exact at26e h write
  · exact at281 h write
  · exact at29b h write
  · exact ateb5 h write
  · exact ated5 h write

end Binary

end JobChannel.Broker.Linked
