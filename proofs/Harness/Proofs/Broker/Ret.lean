import Harness.Proofs.Broker.ReturnFrame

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

variable [DataModel σ] [StackModel σ] {img : ByteArray} {i n : Nat} {ra : Word}
  {vs : List Word} {c : Region} {origin : X86.State σ}

structure Retired (s t : X86.State σ) : Prop where
  step : stepTo s t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  rsp : stackPtr t = stackPtr s + 8
  keep : Keep s t [4]
  mem : t.external = s.external

theorem ret (h : Site c s i) (read : DataReadable s (stackPtr s) 8)
    (target : (stackTop s).toNat < memoryLimit σ)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0xc3]) :
    ∃ t, Retired s t := by
  have code := h.part [0xc3] base bytes
  have pre : DataRetPre (pcAt i) s := ⟨⟨h.rip,read⟩,target⟩
  obtain ⟨t,step,ready,e⟩ := ret_effect_step_data (pcAt i) s h.ready code pre
  have mem : t.external = s.external :=
    ret_effect_exact_data (pcAt i) s h.ready code pre t step
  refine ⟨t,step,ready,e.rip,e.writes,?_,mem⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by simp; simpa using ne) rfl

theorem leaf (h : Cursor c origin s i)
    (sp : stackPtr s = stackPtr origin)
    (stable : ∀ j ∈ preserved, gpr s j = gpr origin j)
    (read : DataReadable origin (stackPtr origin) 8)
    (target : (stackTop origin).toNat < memoryLimit σ)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0xc3])
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ t, LocalPath c origin t ∧ Returned origin t ∧ t.external = origin.external ∧
      dword t 0 = dword s 0 := by
  have top : stackTop s = stackTop origin := by
    change memLoad s.external (stackPtr s) 64 = _
    rw [h.mem,sp]; rfl
  obtain ⟨t,r⟩ := ret h.toSite (by rw [sp]; exact read.of_external_eq h.mem)
    (by rw [top]; exact target) base bytes
  have eq := r.mem.trans h.mem
  refine ⟨t,h.route.join (.cons (by rw [Member,h.rip]; exact range) r.step (.nil _)),⟨r.ready,r.rip.trans top,by rw [r.rsp,sp],?_,
    .still eq⟩,eq,r.keep.dword 0 (by decide)⟩
  intro j ok
  have clean : ∀ j ∈ preserved, j ∉ ([4] : List Reg) := by decide
  exact (r.keep j (clean j ok)).trans (stable j ok)

end Binary

end JobChannel.Broker.Linked
