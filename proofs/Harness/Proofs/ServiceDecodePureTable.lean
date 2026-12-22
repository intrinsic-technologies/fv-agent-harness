import Harness.Proofs.ServiceDecodeDocPlan
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {raw key xs tail : Bytes} {book book' : Archive} {i j a n k stop limit : Nat}
  {r : Kid} {f : Parent} {fs : List Parent} {ks : List Kid} {o : Atom.Output} {again : Resume}

structure Range (raw : Bytes) (book : Archive) (i n : Nat) : Prop where
  index : ∀ l, i ≤ l → l < n → (book l).index = l
  below : ∀ l, i ≤ l → l < n → (book l).next ≤ n
  shape : ∀ l, i ≤ l → l < n → Shape raw (book l)
  kids : ∀ l, i ≤ l → l < n → ∀ k ∈ (book l).kids,
    l < k.index ∧ k.index < (book l).next ∧ (book k.index).toKid = k

structure ArchiveValid (raw : Bytes) (book : Archive) (limit : Nat) : Prop
    extends Range raw book 1 limit where
  lower : 1 < limit
  parsed : Provider.document raw = some (book.tree 1)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
