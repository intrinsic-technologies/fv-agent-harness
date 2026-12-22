import Harness.Proofs.Controller.RecordIds
import Harness.Proofs.Controller.RecordBody
import Harness.Proofs.Controller.ParseMatchSize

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

omit [Bindings] in
theorem keyIndex (k : Nat) :
    idsAddr + (word k <<< 0) + (0 : Word) + (word k <<< 6) = idByte k 0 ∧
    idsAddr + (((word k <<< 6) + word k) <<< 0) + (0 : Word) + (1 : Word) = idByte k 1 := by
  constructor
  · rw [BitVec.shiftLeft_zero,plus_zero,scale64,BitVec.add_assoc,BitVec.add_comm (word k),
      scale65,← plus_zero (idsAddr + word (65*k))]
    exact idPtr k 0
  · rw [scale64,scale65,BitVec.shiftLeft_zero,plus_zero]
    exact idPtr k 1

theorem findId (p : At img s 0x8d2 recordSP) (f : Routines img ed)
    (index : gpr s 12 = word seen) (key : KeyAt s seen call.id)
    (row : RowRefs s idx pos seen (.call call)) :
    ∃ t, Compiled.Cursor (recordCode ed) s t 0x8f1 ∧ IdRefs t seen call.id ∧
      RowRefs t idx pos seen (.call call) ∧ gpr t 4 = gpr s 4 ∧
      gpr t 5 = gpr s 5 ∧ gpr t 13 = gpr s 13 := by
  obtain ⟨a,pa,ea⟩ := at8d2 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at8d5 pa
  obtain ⟨c,pc,ec⟩ := at8d9 pb
  obtain ⟨u,pu,eu⟩ := at8e0 pc
  obtain ⟨v,pv,ev⟩ := at8e4 pu
  obtain ⟨w,pw,ew⟩ := at8e7 pv
  obtain ⟨z,pz,ez⟩ := at8ea pw
  obtain ⟨t,pt,et⟩ := at8ee pz
  have delta : Delta s t (upper recordSP) := .still pt.mem
  have by64 : gpr c 0 = word seen <<< 6 := by rw [ec,eb,ea,index]; rfl
  have reg : gpr c 12 = word seen := by rw [ec,eb,ea]; exact index
  have table : gpr c 1 = idsAddr := by rw [ec]; rfl
  have base : gpr v 3 = idByte seen 0 := by
    have x : gpr u 0 = word seen <<< 6 := by rw [eu]; exact by64
    rw [ev,x,eu,table,reg]; exact (keyIndex seen).1
  have addr : gpr t 12 = idByte seen 1 := by
    have offset : gpr w 0 = (word seen <<< 6) + word seen := by
      have x : gpr v 0 = word seen <<< 6 := by rw [ev,eu]; exact by64
      have y : gpr v 12 = word seen := by rw [ev,eu]; exact reg
      rw [ew,x,y]; rfl
    have start : gpr w 1 = idsAddr := by rw [ew,ev,eu]; exact table
    rw [et,ez,offset,start]; exact (keyIndex seen).2
  refine ⟨t,pt,⟨keyMove delta key,?_,addr⟩,⟨row.limit,rowMove delta row.record row.limit,?_,?_⟩,
    ?_,?_,?_⟩
  · rw [et,ez,ew]; exact base
  · rw [et,ez,ew,ev,eu,ec,eb,ea]; exact row.row
  · rw [et,ez,ew,ev,eu,ec,eb,ea]; exact row.ptr
  all_goals rw [et,ez,ew,ev,eu,ec,eb,ea]; rfl

end Writing

end JobChannel.Controller
