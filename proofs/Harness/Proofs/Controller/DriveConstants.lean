import Harness.Proofs.Controller.DriveWrite
import Harness.Spec.Channel.Harness.Transcript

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
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

open _root_.JobChannel.Harness

inductive Label
  | msg | closeMsg | callId | name | arguments | outputId | output | closeCall
  | slash | digits
  deriving DecidableEq

def Label.bytes : Label → Bytes
  | .msg => literal r#",{"type":"message","role":"assistant","content":[{"type":"output_text","text":""#
  | .closeMsg => literal "\"}]}"
  | .callId => literal r#",{"type":"function_call","call_id":""#
  | .name => literal r#"","name":""#
  | .arguments => literal r#"","arguments":""#
  | .outputId => literal r#""},{"type":"function_call_output","call_id":""#
  | .output => literal r#"","output":""#
  | .closeCall => [34,125]
  | .slash => [92]
  | .digits => literal "0123456789abcdef"

def Label.address : Label → Nat
  | .msg => 0x1ae6
  | .closeMsg => 0x1b36
  | .callId => 0x1b3b
  | .name => 0x1b60
  | .arguments => 0x1ac4
  | .outputId => 0x1b6b
  | .output => 0x1ad9
  | .closeCall => 0x1ad4
  | .slash => 0x1ad7
  | .digits => 0x1ba0

def toolAddr (ed : Edition) (tool : Tool) := constantAt ed (0x1a70 + 12*tool.tag.toNat)

def shortName (tool : Tool) := literal tool.name

structure Constants (s : X86.State σ) (ed : Edition) : Prop where
  string : ∀ l : Label, Stable s (constantAt ed l.address) l.bytes
  names : ∀ tool, Stable s (toolAddr ed tool) (shortName tool)
  lengths : ∀ tool, Stable s (bump (toolAddr ed tool) 11) [(shortName tool).length.toUInt8]

theorem Constants.move (r : Constants s ed) (h : Delta s t hi) : Constants t ed :=
  ⟨fun l => (r.string l).move h,fun k => (r.names k).move h,fun k => (r.lengths k).move h⟩

structure Routines (img : ByteArray) (ed : Edition) : Prop where
  escape : (escapeCode ed).found img
  record : (recordCode ed).found img
  append : appendCode.found img
  drive : dispatchCode.found img

theorem Constants.digit (r : Constants s ed) (lt : i < 16) :
    DataReadable s (bump (constantAt ed 0x1ba0) i) 1 ∧
    memLoad s.external (bump (constantAt ed 0x1ba0) i) 8 = (Harness.digit i).toBitVec := by
  have h := (r.string .digits).source
  have all : ∀ k : Fin 16, Label.digits.bytes[k.val] = Harness.digit k.val := by decide +kernel
  exact ⟨h.read i lt,(resident8 h.data i lt).trans (congrArg UInt8.toBitVec (all ⟨i,lt⟩))⟩

end Writing

end JobChannel.Controller
