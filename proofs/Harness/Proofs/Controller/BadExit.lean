import Harness.Proofs.Controller.ParseExact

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

def BadRow (img : ByteArray) (s : X86.State σ) : Prop :=
  ∃ t, Active img t 0x7ff ∧ CheckedRun s t ∧ Binary.Change s t seenAddr.toNat savedSP.toNat ∧
    (octet t 15 = 0 ∨ dword t 3 ≠ dword t 7)

theorem BadRow.before (h : BadRow img t) (p : Flow img s t j stage) : BadRow img s := by
  obtain ⟨u,a,go,mem,bad⟩ := h
  exact ⟨u,a,p.route.join go,p.patch.change.then mem,bad⟩

theorem pendingFail (p : Active img s 0x7ff) (no : octet s 15 = 0) : BadRow img s :=
  ⟨s,p,.nil _,.still rfl,.inl no⟩

variable [StackModel σ]

theorem errorSelect (p : Active img s 0x7ff) (f : parseCode.found img)
    (bad : octet s 15 = 0 ∨ dword s 3 ≠ dword s 7) :
    ∃ t, Compiled.Cursor parseCode s t 0x827 ∧ stackPtr t = savedSP ∧ gpr t 0 = 1 := by
  obtain ⟨a,pa,ea⟩ := at7ff (p.start f)
  obtain ⟨b,pb,eb,_⟩ := at801 pa
  obtain ⟨c,pc,ec⟩ := at803 pb
  obtain ⟨d,pd,ed⟩ := at806 pc
  obtain ⟨e,pe,ee⟩ := at809 pd
  obtain ⟨g,pg,eg⟩ := at80e pe
  obtain ⟨h,ph,eh,fh⟩ := at817 pg
  obtain ⟨j,pj,ej⟩ := at819 ph
  obtain ⟨k,pk,ek,fk⟩ := at81c pj
  obtain ⟨l,pl,el⟩ := at820 pk
  obtain ⟨t,pt,et⟩ := at823 pl
  have one : dword h 1 = 1 := by rw [dword,eh,eg,ee]; rfl
  have same : dword k 1 = 1 := by rw [dword,ek,ej]; exact one
  refine ⟨t,pt,?_,?_⟩
  · change gpr t 4 = _
    rw [et,el,ek,ej,eh,eg,ee,ed,ec,eb,ea]
    change gpr s 4 + 40 = savedSP
    rw [p.sp]; rfl
  · rw [et,el,same]
    rcases bad with flag | size
    · have bit : octet j 15 = 0 := by
        rw [octet,ej,eh,eg,ee,ed,ec,eb,ea]; exact flag
      rw [fk,bit]; rfl
    · have diff : dword g 3 ≠ dword g 7 := by
        rw [dword,dword,eg,ee,ed,ec,eb,ea]; exact size
      have take : cond h 5 = true := by rw [fh,beq_eq_false_iff_ne.mpr diff]; rfl
      have prior : dword k 0 = 1 := by rw [dword,ek,ej,take,one]; rfl
      rw [prior,ite_self]; rfl

theorem BadRow.returned (bad : BadRow img s) (f : parseCode.found img)
    (stack : Upper s savedSP (saved origin)) :
    ∃ t, CheckedRun s t ∧ Binary.Change s t seenAddr.toNat savedSP.toNat ∧ Returned img origin t 1 := by
  obtain ⟨a,p,go,mem,tests⟩ := bad
  obtain ⟨b,pb,sp,val⟩ := errorSelect p f tests
  have kept : Binary.Change s b seenAddr.toNat savedSP.toNat := mem.then (.still pb.mem)
  have room : Bank b 0 (saved origin) := by
    constructor <;> rw [sp]
    · exact (by decide : floor ≤ savedSP.toNat)
    · exact stack.move kept (Nat.le_refl _)
  obtain ⟨t,pt,eq,ret⟩ := epilogue ⟨p.atPc.advance pb,room⟩ f sp val
  exact ⟨t,(go.join (.parser pb.encoded)).join pt,kept.then (.still eq),ret⟩

end Parsing

end JobChannel.Controller
