import Harness.Proofs.ServiceDecodePureGroup
import Harness.Proofs.ServiceDecodeFamilyEnd
import Harness.Proofs.ServiceDecodeDocAttach
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {raw key xs tail : Bytes} {book book' : Archive} {i j a n k stop limit : Nat}
  {r : Kid} {f : Parent} {fs : List Parent} {ks : List Kid} {o : Atom.Output} {again : Resume}

theorem publishRow {node : Node} (next : node.next = i+1)
    (pos : Position raw node.stop xs) (up : Prepared raw book node.index node.start node.key fs)
    (shape : Shape raw node) (leaf : Leaf raw node.start node.stop node.value (64-fs.length))
    (kids : ∀ x ∈ node.kids, node.index < x.index ∧ x.index < node.next ∧
      (book x.index).toKid = x)
    (tree : Range raw book (node.index+1) node.next) :
    ClosedRow raw (book.record node) i fs node.toKid xs := by
  refine ⟨pos,up.move (fun _ lt => ite_eq_right (Nat.ne_of_lt lt)),
    tree.record shape kids,?_,leaf,shape.nonempty,shape.advance,next⟩
  change (book.record node node.index).toKid = node.toKid
  rw [Archive.record,ite_eq_left rfl]

theorem ClosedRow.close (p : ClosedRow raw book i (f::fs) r xs)
    (depth : fs.length+1 < 64) (eq : ws xs = Close.delimiter f.kind :: tail) :
    let node := f.close r (skip r.stop xs+1)
    ClosedRow raw (book.record node) i fs node.toKid tail := by
  let j := skip r.stop xs+1
  have more : r.stop < j := by have := ws_len xs; unfold j skip; omega
  have wait := p.up
  rw [Prepared] at wait
  obtain ⟨g,prior,up⟩ := wait
  have attached := g.add p.tree p.row p.step p.lt more
  have kind := g.kind
  have lt := g.lt
  have step := p.step
  have start := prior.le
  have stop := p.lt
  have pos := p.pos.punct eq (by unfold Close.delimiter; split <;> decide)
    (by unfold Close.delimiter; split <;> decide)
  have bound : j ≤ raw.length := Nat.le.intro pos.len
  obtain ⟨leaf,object⟩ := prior.finish (child := r) kind p.leaf stop p.pos eq
  rw [show 64 - (fs.length+1) + 1 = 64 - fs.length by omega] at leaf
  have shape : Shape raw (f.close r j) := by
    refine ⟨show f.index < r.next by omega,show f.start < j by omega,bound,
      ?_,attached.ordered,?_,?_⟩
    · change Atom.Meaning f.kind none _
      exact ⟨by omega,⟨fun h => by omega,fun h => by cases h⟩,(fun _ e => by cases e),
        fun e => by omega,fun e => by omega⟩
    · intro one
      change f.kind = 1 at one
      exact ⟨ite_eq_left one,object one⟩
    · intro two
      change f.kind = 2 at two
      exact ite_eq_right (by omega)
  exact publishRow (node := f.close r j) p.next pos up shape leaf attached.live attached.range

theorem ClosedRow.root (p : ClosedRow raw book i [] r xs) (done : ws xs = []) :
    ArchiveValid raw book (i+1) := by
  have h := p.up
  rw [Prepared] at h
  obtain ⟨first,head⟩ := h
  have value := p.leaf.document p.pos head done
  have tree : book.tree 1 = r.value := by
    rw [Archive.tree,← first]
    exact congrArg Kid.value p.row
  have allRows := p.tree
  rw [first,p.next] at allRows
  exact ⟨allRows,by have := p.next; have := p.step; omega,by rw [tree]; exact value⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
