import Kernel.Proofs.SlotPrivateCode

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

inductive FTrack (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → FTrack w C D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Direct.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, FTrack w C D J n ((op.eval x sample).apply x) Q) → FTrack w C D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample, FTrack w C D J n ((op.eval x sample).apply x) Q) → FTrack w C D J (n+1) x Q

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem FTrack.ofDirect (h : Direct.Cert n x Q) : FTrack w C D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g _ ih => exact .issue s eq g ih

theorem FTrack.bind (h : FTrack w C D J n x Q) (next : ∀ y, Q y → FTrack w C D J k y R) :
    FTrack w C D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g fun sample => ih sample next
  | memory s pub priv eq g log _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub priv eq g log fun sample => ih sample next

theorem FTrack.weaken (h : FTrack w C D J n x Q) (f : ∀ y, Q y → R y) : FTrack w C D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem FTrack.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FTrack w C D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FTrack w C D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem FTrack.atPc (eq : x.pc = pc) (p : FTrack w C D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FTrack w C D J n x Q := by
  rw [← eq] at p
  exact p

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace HighCert

inductive FTrack (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → FTrack w C D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, FTrack w C D J n ((op.eval x sample).apply x) Q) → FTrack w C D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample, FTrack w C D J n ((op.eval x sample).apply x) Q) → FTrack w C D J (n+1) x Q

end HighCert

namespace SlotModel.SysTransition

theorem store64_private (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 8 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PrivateLocal
      (_root_.Kernel.Proofs.Direct.SlotModel.HighCert.Form.store64 p rex r am) x := by
  intro m fr g
  change _root_.Kernel.Proofs.Direct.SlotModel.HighCert.Store x.ram
    (x.ea am (3+am.tail.length)) p 8 at g
  exact ⟨_root_.Kernel.Proofs.Direct.SlotModel.SysTransition.region_private g off fr,fun _ => rfl⟩

end SlotModel.SysTransition

slot_rule HighCert.FTrack.ofDirect
slot_rule HighCert.FTrack.bind
slot_rule HighCert.FTrack.weaken
slot_rule HighCert.FTrack.iterate
slot_rule HighCert.FTrack.atPc

end Kernel.Proofs.Direct.SlotModel
