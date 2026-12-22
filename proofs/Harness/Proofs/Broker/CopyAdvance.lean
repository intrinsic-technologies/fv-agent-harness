import Harness.Proofs.Broker.CopyAccess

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

theorem advancePart (h : Cursor l.code origin s l.incAt) :
    ∃ t, Cursor l.code origin t
        (if !(gpr s 0 + 1 == l.cursor l.count) then l.first else l.doneAt) ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  cases l
  · obtain ⟨a,ha,ea⟩ := at272 h
    obtain ⟨b,hb,eb,flag⟩ := at275 ha
    obtain ⟨t,ht,et⟩ := at279 hb
    have ax : gpr a 0 = gpr s 0 + 1 := by rw [ea]; rfl
    rw [flag,ax] at ht
    exact ⟨t,ht,et.trans (eb.trans ea)⟩
  · obtain ⟨a,ha,ea⟩ := at285 h
    obtain ⟨b,hb,eb,flag⟩ := at288 ha
    obtain ⟨t,ht,et⟩ := at28c hb
    have ax : gpr a 0 = gpr s 0 + 1 := by rw [ea]; rfl
    rw [flag,ax] at ht
    exact ⟨t,ht,et.trans (eb.trans ea)⟩
  · obtain ⟨a,ha,ea⟩ := at29f h
    obtain ⟨b,hb,eb,flag⟩ := at2a2 ha
    obtain ⟨t,ht,et⟩ := at2a6 hb
    have ax : gpr a 0 = gpr s 0 + 1 := by rw [ea]; rfl
    rw [flag,ax] at ht
    exact ⟨t,ht,et.trans (eb.trans ea)⟩
  · obtain ⟨a,ha,ea⟩ := ateb8 h
    obtain ⟨b,hb,eb,flag⟩ := atebb ha
    obtain ⟨t,ht,et⟩ := atebf hb
    have ax : gpr a 0 = gpr s 0 + 1 := by rw [ea]; rfl
    rw [flag,ax] at ht
    exact ⟨t,ht,et.trans (eb.trans ea)⟩
  · obtain ⟨a,ha,ea,flag⟩ := ated9 h
    obtain ⟨t,ht,et⟩ := atedc ha
    rw [flag] at ht
    exact ⟨t,ht,et.trans ea⟩

end Binary

end JobChannel.Broker.Linked
