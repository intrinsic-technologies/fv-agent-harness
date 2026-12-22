import Harness.Proofs.ServiceDecodeDocAttach
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc
variable {book book' : Archive} {fs : List Parent} {f : Parent} {key : Bytes}
  {r : Kid} {again : Resume} {o : Atom.Output}

theorem publish {node : Node}
    (post : Close.Posted s t u raw.length i node.stop fs.length node.index xs)
    (next : node.next = i+1) (pos : Position raw node.stop xs)
    (wait : Waiting s raw t.external book node.index node.start node.key fs)
    (data : DataAt t.external node.index node.start node.stop node.kind node.string)
    (shape : Shape raw node)
    (leaf : Leaf raw node.start node.stop node.value (64-fs.length))
    (kids : Kids t.external book node.kind (node.index+1) node.next node.stop node.kids)
    (forest : Forest t.external raw book (node.index+1) node.next node.stop) :
    PostedChild s u raw (book.record node) i fs node.toKid xs := by
  obtain ⟨pc,diff,link⟩ := post
  have step := shape.advance
  have lt := shape.nonempty
  have := pc.high
  have := pc.cursor.fit
  have hi : node.index ≤ 65536 := by omega
  have fit : node.stop ≤ 4194304 := by omega
  have small : node.start ≤ 4194304 := by omega
  obtain ⟨_,safe,fields⟩ := Keep.closed pc.args hi fit fs.length
  have keep := (Keep.closed pc.args hi small fs.length).1
  have off : ∀ k, Protected (node.index+1) node.next node.stop k →
      ¬ (Close.WriteRow node.index k ∨ Moved s k) :=
    fun k h => safe k (by unfold Protected at h ⊢; omega)
  have kids' := kids.move (book' := book) (by omega) fit diff off (Nat.le_refl _)
    (fun _ _ _ => rfl)
  have forest' := forest.move (book' := book) (by omega) fit diff off (Nat.le_refl _)
    (fun _ _ _ => rfl)
  rw [← next] at link
  have row : Row u.external node :=
    ⟨data.move hi fit diff fields (Nat.le_refl _),link,kids'.names⟩
  refine ⟨pc,pos,wait.move pc.args hi small pc.more diff keep ?_,
    forest'.record shape row ?_,?_,link.nextField,leaf,lt,step,next⟩
  · intro a ha
    exact ite_eq_right (Nat.ne_of_lt ha)
  · intro a ha
    obtain ⟨lo,adv,bound,_,eq⟩ := kids.live a ha
    exact ⟨lo,by omega,eq⟩
  · change (book.record node node.index).toKid = node.toKid
    rw [Archive.record,ite_eq_left rfl]

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
