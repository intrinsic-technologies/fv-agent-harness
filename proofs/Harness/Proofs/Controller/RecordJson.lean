import Harness.Proofs.Controller.RecordTables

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

open _root_.JobChannel.Harness

def assistant (body : Bytes) := Label.msg.bytes ++ escape body
def paired (c : Call) :=
  c.id ++ Label.name.bytes ++ shortName c.tool ++ Label.arguments.bytes ++
    escape c.args ++ Label.outputId.bytes ++ c.id ++ Label.output.bytes
def rendered (c : Call) (gap : Bytes) :=
  Label.callId.bytes ++ paired c ++ gap ++ Label.closeCall.bytes

section
omit [Bindings]

theorem idEscape (b : UInt8) (h : idChar b = true) : Harness.escapeByte b = [b] := by
  have test : ∀ i : Fin 256, idChar i.val.toUInt8 = true →
      Harness.escapeByte i.val.toUInt8 = [i.val.toUInt8] := by decide +kernel
  have back : b.toNat.toUInt8 = b := UInt8.toNat_inj.mp (Parsing.encodeSize b.toNat_lt)
  have ok := test ⟨b.toNat,b.toNat_lt⟩
  change idChar b.toNat.toUInt8 = true → Harness.escapeByte b.toNat.toUInt8 =
    [b.toNat.toUInt8] at ok
  rw [back] at ok
  exact ok h

theorem escapeId (h : raw.all idChar = true) : escape raw = raw := by
  induction raw with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    change Harness.escapeByte b ++ escape bs = _
    rw [idEscape b h.1,ih h.2]; rfl

theorem escapeTool (t : Tool) : escape (shortName t) = shortName t := by
  cases t <;> decide +kernel

theorem assistantJson (b : Bytes) :
    assistant b ++ Label.closeMsg.bytes = (Record.message b).json := by
  simp only [assistant,Record.json,quoted,List.append_assoc]
  rfl

theorem callJson (valid : call.valid = true) (out : Frame) :
    rendered call (escape out.body) = (Record.call call out).json := by
  have allowed : call.id.all idChar = true := by
    simp only [Call.valid,Bool.and_eq_true] at valid
    exact valid.1.1.2
  have named : escape (literal call.tool.name) = shortName call.tool := escapeTool call.tool
  simp only [rendered,paired,Record.json,quoted,escapeId allowed,named,List.append_assoc]
  rfl

theorem callSize (valid : call.valid = true) (sz : gap.length = 6 * resultMax) :
    (rendered call gap).length = (Item.call call).reserve := by
  rw [Item.reserve,← callJson valid]
  simp only [rendered,List.length_append,show escape [] = [] by rfl,List.length_nil,sz]
  omega

end

end Writing

end JobChannel.Controller
