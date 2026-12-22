import Kernel.Proofs.ProcessFilePoolForkGrow
import Kernel.Proofs.ProcessOutsideForkCopy

namespace Kernel.Proofs.Direct.ProcessFilePool.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.ForkTame (Stamped ChildN)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Scope (c : Fin 16) (p : Addr) : Prop := ProcessOutside.Fork.Protected p ∧ ¬ ChildN c p
def Extra (c : Fin 16) (p : Addr) : Prop := Scope c p ∨ (c ≠ 1 ∧ Headers p)

inductive Cert (c : Fin 16) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Cert c 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Stamped pc op → x.pc = pc → op.guard x →
      (∀ q, Avoids (Scope c) (op.eval x q).write.journal) →
      (∀ q, c ≠ 1 → Growth x.ram ((op.eval x q).apply x).ram) →
      (∀ q, Cert c n ((op.eval x q).apply x) Q) → Cert c (n+1) x Q

namespace Cert
variable {c : Fin 16} {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem original (h : Cert c n x Q) : AvoidCert (Scope c) Stamped n x Q := by
  induction h with
  | done post => exact .done post
  | issue site ip g safe _ _ ih => exact .issue site ip g safe ih

theorem bind (h : Cert c n x Q) (next : ∀ y, Q y → Cert c k y R) : Cert c (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | issue site ip g safe step _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g safe step fun q => ih q next

theorem weaken (h : Cert c n x Q) (f : ∀ y, Q y → R y) : Cert c n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem keepPresent (code : Cert c n x Q) :
    Cert c n x (fun v => Q v ∧ (Direct.Present x.ram → Direct.Present v.ram)) := by
  induction code with
  | done post => exact .done ⟨post,id⟩
  | @issue n x Q pc op site ip guard safe step _ ih =>
    refine .issue site ip guard safe step fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval x sample).write.present pr)⟩

theorem extra (h : AvoidCert (Extra c) Stamped n x Q) : Cert c n x Q := by
  induction h with
  | done result => exact .done result
  | @issue n x _ pc op site atPc g safe _ ih =>
    refine .issue site atPc g (fun q => (safe q).mono fun _ hit => .inl hit) ?_ ih
    intro q peer
    have fr := SlotModel.SysTransition.journalFrame (z := (op.eval x q).write) x.ram (safe q).2
    exact Growth.ofHeaders (fr.mono fun _ hp => .inr ⟨peer,hp⟩)

theorem narrow (c : Fin 16) (h : AvoidCert ProcessOutside.Fork.Protected Stamped n x Q) : Cert c n x Q := by
  apply extra
  exact h.mono fun _ hp => hp.elim (fun k => k.1) (fun k => .inl (.inl (.inr (Headers.files k.2))))

theorem jump {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : Stamped pc (Direct.Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : Cert c n {x with pc := dest} Q) :
    Cert c (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) (fun _ _ => Growth.ofHeaders (.refl _)) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]
    exact low
  · change Cert c n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]
    exact cont

theorem one (h : AvoidCert (Scope c) Stamped 1 x Q)
    (effect : ∀ y, Q y → Growth x.ram y.ram) : Cert c 1 x Q := by
  cases h with
  | issue site atPc guard safe cont =>
    refine .issue site atPc guard safe ?_ ?_
    · intro q _
      cases cont q with
      | done post => exact effect _ post
    intro q
    cases cont q with
    | done post => exact .done post

end Cert
end Kernel.Proofs.Direct.ProcessFilePool.Fork
