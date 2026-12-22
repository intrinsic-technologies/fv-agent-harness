import Kernel.Proofs.IngressRunPrice
import Kernel.Proofs.IngressRunLeaf

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Stamp (pc : Addr) (op : Form) : Prop where
  book : ∃ f, op.book = record (profile pc).1 (profile pc).2.use f
  keep : ∀ x q, clearStatusFlags (op.eval x q).flags = clearStatusFlags x.flags

structure Site (pc : Addr) (op : Form) : Prop where
  base : SlotModel.Site pc op
  stamp : Stamp pc op

theorem Site.make {pc : Addr} {op : Form} (base : SlotModel.Site pc op)
    (n : Nat) (k : Spend) (f : Addr → Bool) (price : profile pc = (n,k))
    (book : op.book = record n k.use f)
    (keep : ∀ x q, clearStatusFlags (op.eval x q).flags = clearStatusFlags x.flags) :
    Site pc op :=
  ⟨base,⟨f,by rw [price]; exact book⟩,keep⟩

structure LoadAt (pc : Addr) (code : List UInt8) (len bits : Nat) (dst : BitVec 5)
    (am : AddrMode) : Prop where
  base : IngressFilter.LoadAt pc code len bits dst am
  price : profile pc = (len,.load)

theorem LoadAt.stamp {pc : Addr} {code : List UInt8} {len bits : Nat} {dst : BitVec 5}
    {am : AddrMode} (h : LoadAt pc code len bits dst am) (p : Addr) :
    Stamp pc (fetch p code len bits dst am) :=
  ⟨⟨fun _ => false,by rw [h.price]; rfl⟩,fun _ _ => rfl⟩

inductive Leaf (D : Addr → Prop) : List Addr → View → (View → Prop) → Prop where
  | done {x : View} {Q : View → Prop} : Q x → Leaf D [] x Q
  | issue {x : View} {pc : Addr} {op : Form} {ps : List Addr} {Q : View → Prop} :
      Site pc op → x.pc = pc → op.guard x →
      (∀ sample, (op.eval x sample).write = .none) →
      (∀ sample, Leaf D ps ((op.eval x sample).apply x) Q) →
      Leaf D (pc :: ps) x Q
  | read {x : View} {pc p : Addr} {code : List UInt8} {len bits : Nat} {dst : BitVec 5}
      {am : AddrMode} {ps : List Addr} {Q : View → Prop} :
      LoadAt pc code len bits dst am → x.pc = pc →
      Source D x.ram p (bits/8) → x.ea am len = p →
      Leaf D ps ⟨pc + bump len,x.put dst ((memLoad x.ram p bits).setWidth 64),x.flags,x.ram⟩ Q →
      Leaf D (pc :: ps) x Q

namespace Leaf

theorem erase {D : Addr → Prop} {ps : List Addr} {v : View} {Q : View → Prop}
    (h : Leaf D ps v Q) : IngressFilter.Leaf D ps v Q := by
  induction h with
  | done q => exact .done q
  | issue site ip guard nw _ ih => exact .issue site.base ip guard nw ih
  | read site ip src ea _ ih => exact .read site.base ip src ea ih

end Leaf
end Kernel.Proofs.Direct.IngressFilter.Timed
