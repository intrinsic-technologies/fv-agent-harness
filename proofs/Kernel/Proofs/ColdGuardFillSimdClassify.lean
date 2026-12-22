import Kernel.Proofs.ColdGuardFillSimdAdd
import Kernel.Proofs.ColdGuardFillSimdSaturate
import Kernel.Proofs.ColdGuardFillSimdLogic
import Kernel.Proofs.ColdGuardFillSimdExtrema
import Kernel.Proofs.ColdGuardFillSimdProduct
import Kernel.Proofs.ColdGuardFillSimdShiftMore
import Kernel.Proofs.ColdGuardFillSimdShift

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false

theorem classify [inst : Bindings] {x : BitVec 8} (h : x ∈ fxPacked) :
    (∃ (f : Binary) (both : Bool), Dispatch x (f.decodeMode both)) ∨
      x = 0xd6 ∨ x = 0xd7 ∨ x = 0xe6 ∨ x = 0xe7 ∨ x = 0xf7 := by
  simp only [fxPacked,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨psrl 16 (by decide),false,d1⟩
  · exact .inl ⟨psrl 32 (by decide),false,d2⟩
  · exact .inl ⟨psrl 64 (by decide),false,d3⟩
  · exact .inl ⟨padd 64 (by decide),true,d4⟩
  · exact .inl ⟨pmullw,false,d5⟩
  · exact .inr (by decide)
  · exact .inr (by decide)
  · exact .inl ⟨psubus 8 (by decide),false,d8⟩
  · exact .inl ⟨psubus 16 (by decide),false,d9⟩
  · exact .inl ⟨pminub,false,da⟩
  · exact .inl ⟨pand,false,db⟩
  · exact .inl ⟨paddus 8 (by decide),false,dc⟩
  · exact .inl ⟨paddus 16 (by decide),false,dd⟩
  · exact .inl ⟨pmaxub,false,de⟩
  · exact .inl ⟨pandn,false,df⟩
  · exact .inl ⟨pavg 8 (by decide),false,e0⟩
  · exact .inl ⟨psra 16 (by decide),false,e1⟩
  · exact .inl ⟨psra 32 (by decide),false,e2⟩
  · exact .inl ⟨pavg 16 (by decide),false,e3⟩
  · exact .inl ⟨pmulhuw,false,e4⟩
  · exact .inl ⟨pmulhw,false,e5⟩
  · exact .inr (by decide)
  · exact .inr (by decide)
  · exact .inl ⟨psubs 8 (by decide),false,e8⟩
  · exact .inl ⟨psubs 16 (by decide),false,e9⟩
  · exact .inl ⟨pminsw,false,ea⟩
  · exact .inl ⟨por,false,eb⟩
  · exact .inl ⟨padds 8 (by decide),false,ec⟩
  · exact .inl ⟨padds 16 (by decide),false,ed⟩
  · exact .inl ⟨pmaxsw,false,ee⟩
  · exact .inl ⟨pxor,false,ef⟩
  · exact .inl ⟨psll 16 (by decide),false,f1⟩
  · exact .inl ⟨psll 32 (by decide),false,f2⟩
  · exact .inl ⟨psll 64 (by decide),false,f3⟩
  · exact .inl ⟨pmuludq,true,f4⟩
  · exact .inl ⟨pmaddwd,false,f5⟩
  · exact .inl ⟨psadbw,false,f6⟩
  · exact .inr (by decide)
  · exact .inl ⟨psub 8 (by decide),false,f8⟩
  · exact .inl ⟨psub 16 (by decide),false,f9⟩
  · exact .inl ⟨psub 32 (by decide),false,fa⟩
  · exact .inl ⟨psub 64 (by decide),true,fb⟩
  · exact .inl ⟨padd 8 (by decide),false,fc⟩
  · exact .inl ⟨padd 16 (by decide),false,fd⟩
  · exact .inl ⟨padd 32 (by decide),false,fe⟩

end Kernel.Proofs.Direct.UserInstr.Packed
