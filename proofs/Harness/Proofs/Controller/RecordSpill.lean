import Harness.Proofs.Controller.RecordCallBody
import Harness.Proofs.Controller.RecordStores
import Harness.Proofs.Controller.ParseFlow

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

open Parsing

structure Selected (s : X86.State σ) (idx pos seen : Nat) (c : Harness.Call) (mode : Bool)
    (out : Bytes) : Prop where
  row : RowRefs s idx pos seen (.call c)
  key : KeyAt s seen c.id
  index : gpr s 12 = word seen
  args : ResultArgs s mode out

variable [Separate σ]

theorem saveCount (p : At img s 0x8af recordSP) (f : Routines img ed)
    (row : RowRefs s idx pos seen (.call call)) (key : KeyAt s seen call.id)
    (bp : gpr s 5 = recordBP) (flag : dword s 6 = reserveFlag mode)
    (output : Output s mode out) (len : dword s 2 = word32 out.length)
    (buf : Buffer s d) :
    ∃ t, At img t 0x8b9 recordSP ∧ CheckedTravel s t ∧ Delta s t (recordSP+8).toNat ∧
      Selected t idx pos seen call mode out ∧ Buffer t d := by
  obtain ⟨a,pa,ea⟩ := at8af (p.start f.record)
  have prev := p.read pa (by rw [ea]; rfl)
  have loc : gpr a 5 + (-44#64) = countAddr := by
    rw [ea]; change gpr s 5 + (-44#64) = _
    rw [bp]; rfl
  obtain ⟨b,w⟩ := at8b2 pa.toSite (by rw [loc]; exact prev.last.space.stack.write _ _)
  have bytes : dword a 2 = word32 out.length := by rw [dword,ea]; exact len
  rw [loc,bytes] at w
  have marked : Placed img b 0x8b5 := prev.last.point.modified w.change (by decide) w.ready w.rip
  have room := prev.last.space.move w.change
  have q : At img b 0x8b5 recordSP :=
    ⟨marked,room,by change gpr b 4 = _; rw [w.regs,ea]; exact p.depth⟩
  have path := prev.route.join (.step prev.last.point.rip w.checked)
  have m : Delta s b (recordSP+8).toNat :=
    (Delta.still pa.mem).then ((Delta.stack w.change (by decide)).widen (by decide))
  have record := rowMove m row.record row.limit
  have x : gpr b 15 + 4 = field idx 4 := by
    have eq : gpr b 15 = field idx 0 := by rw [w.regs,ea]; exact row.row
    rw [eq]; exact fieldPlus idx 4
  obtain ⟨t,pt,et⟩ := at8b5 (q.start f.record)
    (by rw [x]; exact (InData.field row.limit).read q.space)
  rw [x,record.name call rfl,widen32 (idLimit (by have := key.limit; omega))] at et
  have last := q.read pt (by rw [et]; rfl)
  have change := m.then (.still pt.mem)
  have input := unchanged ((unchanged buf pa.mem).later w.change (by decide) (by decide)) pt.mem
  refine ⟨t,last.last,path.join last.route,change,
    ⟨⟨row.limit,rowMove change row.record row.limit,?_,?_⟩,keyMove change key,?_,
    ⟨output.move change,?_,?_,?_⟩⟩,input⟩
  · rw [et,w.regs,ea]; exact row.row
  · rw [et,w.regs,ea]; exact row.ptr
  · rw [et]; rfl
  · rw [et,w.regs,ea]; exact bp
  · rw [dword,et,w.regs,ea,flag]
    cases mode <;> rfl
  · rw [pt.mem]; exact load w (by decide) (by decide)

end Writing

end JobChannel.Controller
