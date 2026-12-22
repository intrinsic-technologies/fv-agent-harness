import Harness.Proofs.Controller.OfferSites
import Harness.Proofs.Controller.Frame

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

theorem headerBranch (f : sendCode.found img) (p : FrameAt img s 0xf3 2 vs) :
    ∃ t, Compiled.Cursor sendCode s t (if dword s 0 == 0 then 0x110 else 0x104) ∧
      FrameAt img t (if dword s 0 == 0 then 0x110 else 0x104) 2 vs ∧
      Keep s t [0,1,13] ∧ gpr t 0 = 2 ∧ gpr t 13 = 2 := by
  obtain ⟨a,ha,ea⟩ := atf3 (Compiled.start (p.site f))
  obtain ⟨b,hb,eb⟩ := atf5 ha
  obtain ⟨c,hc,ec⟩ := atfb hb
  obtain ⟨u,hu,eu,z⟩ := at100 hc
  obtain ⟨t,ht,et⟩ := at102 hu
  have reg : dword c 1 = dword s 0 := by rw [dword,ec,eb,ea]; exact low32 _
  rw [z,reg] at ht
  have kept : Keep s t [0,1,13] := by
    intro r off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [et,eu,ec,eb,ea]
    simp only [setReg,off.1,off.2.1,off.2.2,↓reduceIte]
  exact ⟨t,ht,p.move ht (kept 4 (by decide)),kept,by rw [et,eu,ec]; rfl,by rw [et,eu,ec,eb]; rfl⟩

theorem headerFailure (f : sendCode.found img) (p : FrameAt img s 0xf3 2 vs)
    (failed : gpr s 0 = 2) :
    ∃ t, Compiled.Cursor sendCode s t 0x1b9 ∧ FrameAt img t 0x1b9 2 vs ∧
      Keep s t [0,1,13] ∧ gpr t 13 = 2 := by
  obtain ⟨a,ha,pa,kept,val,io⟩ := headerBranch f p
  rw [dword,failed,ite_eq_right (by decide)] at ha pa
  obtain ⟨b,hb,eb,z⟩ := at104 ha
  obtain ⟨t,ht,et⟩ := at106 hb
  rw [z,dword,val,ite_eq_left (by decide)] at ht
  rw [eb] at et
  exact ⟨t,ht,p.move ht (by change gpr t 4 = _; rw [et]; exact kept 4 (by decide)),
    fun r ok => by rw [et]; exact kept r ok,by rw [et,io]⟩

theorem bodyBranch (f : sendCode.found img) (p : FrameAt img s 0x124 2 vs) :
    ∃ t, Compiled.Cursor sendCode s t (if !(dword s 0 == 0) then 0x1b9 else 0x12c) ∧
      FrameAt img t (if !(dword s 0 == 0) then 0x1b9 else 0x12c) 2 vs ∧ gpr t = gpr s := by
  obtain ⟨a,ha,ea,z⟩ := at124 (Compiled.start (p.site f))
  obtain ⟨t,ht,et⟩ := at126 ha
  rw [z] at ht
  rw [ea] at et
  exact ⟨t,ht,p.move ht (by change gpr t 4 = _; rw [et]; rfl),et⟩

end JobChannel.Controller
