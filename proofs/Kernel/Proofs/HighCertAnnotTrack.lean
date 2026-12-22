import Kernel.Proofs.HighCertPrivateTrack
import Kernel.Proofs.LoaderBoundaryAvoid

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

inductive ATrack (C : Prop) (K : Addr → Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrack C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Direct.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ATrack C K D J n ((op.eval x sample).apply x) Q) → ATrack C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ATrack C K D J n ((op.eval x sample).apply x) Q) → ATrack C K D J (n+1) x Q

variable {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrack.ptrack (h : ATrack C K D J n x Q) : PTrack C D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g _ _ ih => exact .issue s eq g ih
  | memory s priv eq g log _ _ ih => exact .memory s priv eq g log ih

theorem ATrack.track (h : ATrack C K D J n x Q) : Track D J n x Q := h.ptrack.track

theorem ATrack.ofAvoid (h : LoaderBoundary.AvoidCert K Direct.Site n x Q) : ATrack C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih => exact .issue site ip g (fun q p v mem => (safe q).2 p v mem) ih

theorem ATrack.mono (h : ATrack C K D J n x Q) (sub : ∀ p, K' p → K p) : ATrack C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) ih
  | memory s priv eq g log st _ ih =>
    exact .memory s priv eq g log (fun q p v mem hk => st q p v mem (sub p hk)) ih

theorem ATrack.bind (h : ATrack C K D J n x Q) (next : ∀ y, Q y → ATrack C K D J k y R) :
    ATrack C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st fun sample => ih sample next
  | memory s priv eq g log st _ ih =>
    rw [Nat.succ_add]
    exact .memory s priv eq g log st fun sample => ih sample next

theorem ATrack.weaken (h : ATrack C K D J n x Q) (f : ∀ y, Q y → R y) : ATrack C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrack.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrack C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrack C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ATrack.atPc (eq : x.pc = pc) (p : ATrack C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrack C K D J n x Q := by
  rw [← eq] at p
  exact p

end Kernel.Proofs.Direct.HighCert
