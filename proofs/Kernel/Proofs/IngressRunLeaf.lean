import Kernel.Proofs.IngressRunSource

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y : View} {p a pc : Addr} {w : InitialWorld}
  {am : AddrMode} {len bits n : Nat} {dst : BitVec 5} {code : List UInt8}
  {m : Ram} {ps qs : List Addr} {Q R : View → Prop}

theorem Low.outsideKey (h : Low m a p n) (hw : valid w) (i : Nat) (hi : i < n) :
    ¬ w.inPayload 3 (p + bump i) := by
  have := h.bounds.1
  rw [payload_iff hw]
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem fetch_key (p code len bits dst am) (hw : valid w) (x : View) (m : Ram)
    (fr : Frame (fun p => ¬ w.inPayload 3 p) x.ram m) (g : (fetch p code len bits dst am).guard x) :
    (fetch p code len bits dst am).guard {x with ram := m} ∧
      ∀ q, (fetch p code len bits dst am).eval {x with ram := m} q =
        (fetch p code len bits dst am).eval x q := by
  change Low x.ram (x.ea am len) p (bits/8) at g
  refine ⟨⟨g.eq,g.bounds,fun i hi => ?_⟩,fun q => ?_⟩
  · rw [fr _ (g.outsideKey hw i hi)]
    exact g.present i hi
  · have rd : memLoad m p bits = memLoad x.ram p bits :=
      memLoad_congr fun i hi => congrArg (fun b : Option UInt8 => b.getD 0)
        (fr _ (g.outsideKey hw i hi))
    simp only [fetch,View.put,rd]

inductive Leaf (D : Addr → Prop) : List Addr → View → (View → Prop) → Prop where
  | done {x : View} {Q : View → Prop} : Q x → Leaf D [] x Q
  | issue {x : View} {pc : Addr} {op : Form} {ps : List Addr} {Q : View → Prop} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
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

theorem path (h : Leaf D ps x Q) : Path D ps.length x Q := by
  induction h with
  | done q => exact .done q
  | issue site ip guard _ _ ih => exact .issue site ip guard ih
  | read site ip src ea _ ih => exact site.step ip src ea ih

theorem bind (h : Leaf D ps x Q) (next : ∀ y, Q y → Leaf D qs y R) :
    Leaf D (ps ++ qs) x R := by
  induction h with
  | done q => exact next _ q
  | issue site ip guard nw _ ih => exact .issue site ip guard nw (fun q => ih q next)
  | read site ip src ea _ ih => exact .read site ip src ea (ih next)

theorem weaken (h : Leaf D ps x Q) (next : ∀ y, Q y → R y) : Leaf D ps x R := by
  simpa only [List.append_nil] using h.bind (qs := []) (R := R) fun y q => .done (next y q)

theorem atPc (ip : x.pc = pc) (h : Leaf D ps ⟨pc,x.regs,x.flags,x.ram⟩ Q) : Leaf D ps x Q := by
  rw [← ip] at h
  exact h

theorem head (h : Leaf D (pc :: ps) x Q) : x.pc = pc := by
  cases h with
  | issue _ ip _ _ _ => exact ip
  | read _ ip _ _ _ => exact ip

end Leaf
end Kernel.Proofs.Direct.IngressFilter
