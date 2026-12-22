import Harness.Proofs.Controller.RecordProgress
import Harness.Proofs.Controller.ReplyFields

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

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}

def acceptsResult (r : ReplyHead) : Prop :=
  (r.tag = 0x80 ∨ r.tag = 0x81) ∧ r.size ≤ Harness.resultMax

instance (r : ReplyHead) : Decidable (acceptsResult r) := by unfold acceptsResult; infer_instance

omit [Bindings] in
theorem resultTag (tag : UInt8) :
    condHolds 15 (cmpSpec tag.toBitVec 0x81) = !decide (tag = 0x80 ∨ tag = 0x81) := by
  have all : ∀ i : Fin 256, condHolds 15 (cmpSpec (UInt8.ofNat i.val).toBitVec 0x81) =
      !decide (UInt8.ofNat i.val = 0x80 ∨ UInt8.ofNat i.val = 0x81) := by decide
  simpa only [UInt8.ofNat_toNat] using all ⟨tag.toNat,tag.toNat_lt⟩

omit [Bindings] in
theorem resultProtocol (r : ReplyHead) :
    Harness.Pipe.result.accepts r.tag r.size = true ↔ acceptsResult r := by
  simp only [Harness.Pipe.accepts,decide_eq_true_eq,acceptsResult]

omit [Bindings] in
theorem resultFrame (ok : acceptsResult r) (len : data.length = r.size) :
    r.bytes ++ data = (Harness.Frame.mk r.tag data).bytes ∧
    (Harness.Frame.mk r.tag data).ok .result := by
  constructor
  · simp only [Harness.Frame.bytes,Harness.Frame.header,ReplyHead.bytes,len]
  · change Harness.Pipe.result.accepts r.tag data.length = true
    rw [len,resultProtocol]; exact ok

end Dispatch

end JobChannel.Controller
