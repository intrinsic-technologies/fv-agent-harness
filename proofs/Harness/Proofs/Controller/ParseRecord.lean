import Harness.Proofs.Controller.ParseFields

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
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

def kind : Harness.Item → UInt8
  | .message _ => 7
  | .call c => c.tool.tag

def content : Harness.Item → Bytes
  | .message b => b
  | .call c => c.args

def atLength (pos : Nat) : Harness.Item → Nat
  | .message _ => pos + 1
  | .call c => pos + 2 + c.id.length

def atBody (pos : Nat) (x : Harness.Item) := atLength pos x + 4

structure RecordAt (s : X86.State σ) (idx pos seen : Nat) (item : Harness.Item) : Prop where
  code : memLoad s.external (field idx 0) 32 = word32 (kind item).toNat
  name : ∀ c, item = .call c → memLoad s.external (field idx 4) 32 = word32 seen
  window : BodyFields s idx (atBody pos item) (content item).length
  bytes : Resident s.external (bump replyAddr (atBody pos item)) (content item)
  fits : atBody pos item + (content item).length ≤ replyMax

variable {p : Limit}

theorem RecordAt.keep (h : RecordAt s idx pos seen item) (m : Patch s t p)
    (safe : Safe p) (index : idx < 8) (bound : row (idx+1) ≤ p.items) :
    RecordAt t idx pos seen item := by
  have w := h.window.keep m safe index bound
  rw [rowNext] at bound
  have fit := h.fits
  have low : usedAddr.toNat ≤ replyAddr.toNat := by decide
  have start : replyAddr.toNat + replyMax = row 0 := by decide
  have high : row 0 ≤ 2^64 := by decide
  have addr := offset (pos := atBody pos item) (by omega)
  exact ⟨(m.fieldKept safe index (by decide) (by omega)).trans h.code,
    fun c eq => (m.fieldKept safe index (by decide) (by omega)).trans (h.name c eq),
    w,m.bytes h.bytes (by omega) (fun _ _ _ => safe.before (by omega) (by omega)),fit⟩

def Records (s : X86.State σ) : Nat → Nat → Nat → List Harness.Item → Prop
  | _, _, _, [] => True
  | idx,pos,seen,x :: xs => RecordAt s idx pos seen x ∧
    Records s (idx+1) (pos+x.encode.length) (seen+(Harness.ids [x]).length) xs

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem endOffset (pos : Nat) (x : Harness.Item) :
    pos + x.encode.length = atBody pos x + (content x).length := by
  cases x <;>
    simp [atBody,atLength,content,Harness.Item.encode,Harness.Frame.bytes,Harness.Frame.header,
      le32] <;> omega

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem dataAt (src : Suffix s pos size (le32 body.length ++ (body ++ rest))) :
    Resident s.external (bump replyAddr (pos+4)) body ∧ pos+4+body.length ≤ replyMax := by
  have bytes := src.cut (d := le32 body.length)
  have fit := bytes.fit
  rw [List.length_append,show (le32 body.length).length = 4 from rfl] at fit
  exact ⟨bytes.bytes.head,by omega⟩

end Parsing

end JobChannel.Controller
