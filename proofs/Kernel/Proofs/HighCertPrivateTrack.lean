import Kernel.Proofs.HighCert
import Kernel.Proofs.SysTransitionReadsMemory

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

inductive PTrack (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → PTrack C D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Direct.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, PTrack C D J n ((op.eval x sample).apply x) Q) → PTrack C D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample, PTrack C D J n ((op.eval x sample).apply x) Q) → PTrack C D J (n+1) x Q

variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem PTrack.track (h : PTrack C D J n x Q) : Track D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g _ ih => exact .issue s eq g ih
  | memory s _ eq g log _ ih => exact .memory s eq g log ih

theorem PTrack.ofDirect (h : Direct.Cert n x Q) : PTrack C D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g _ ih => exact .issue s eq g ih

theorem PTrack.bind (h : PTrack C D J n x Q) (next : ∀ y, Q y → PTrack C D J k y R) :
    PTrack C D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g fun sample => ih sample next
  | memory s priv eq g log _ ih =>
    rw [Nat.succ_add]
    exact .memory s priv eq g log fun sample => ih sample next

theorem PTrack.weaken (h : PTrack C D J n x Q) (f : ∀ y, Q y → R y) : PTrack C D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem PTrack.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → PTrack C D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    PTrack C D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem PTrack.atPc (eq : x.pc = pc) (p : PTrack C D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    PTrack C D J n x Q := by
  rw [← eq] at p
  exact p

end Kernel.Proofs.Direct.HighCert
