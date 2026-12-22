import Harness.Proofs.Controller.RecordCheck
import Harness.Proofs.Controller.EscapeWrite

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

def Piece (img : ByteArray) (ed : Edition) (origin : X86.State σ) (i j : Nat) (raw : Bytes) :=
  ∀ {s : X86.State σ} {d : Bytes}, At img s i recordSP → Constants s ed →
    Delta origin s (upper recordSP) → Fixed origin s → Buffer s d →
    ∃ t, Checked img s t recordSP j 0x9da d raw

theorem Piece.run (w : Piece img ed s i j raw)
    (p : At img s i recordSP) (r : Constants s ed) (buf : Buffer s d) :
    ∃ t, Checked img s t recordSP j 0x9da d raw :=
  w p r (.still rfl) (.refl _) buf

theorem Piece.then (w : Piece img ed origin i j raw) (q : Piece img ed origin j k data) :
    Piece img ed origin i k (raw ++ data) := by
  intro s d p r delta fixed buf
  obtain ⟨a,ha⟩ := w p r delta fixed buf
  by_cases fit : d.length + raw.length ≤ maxRequest
  · obtain ⟨t,ht⟩ := q (ha.good fit) (r.move ha.flow.delta) (delta.then ha.flow.delta)
      (fixed.then ha.fixed) (ha.buf fit)
    exact ⟨t,ha.then fit ht⟩
  · exact ⟨a,ha.stop fit⟩

end Writing

end JobChannel.Controller
