import Kernel.Proofs.NicAdminMacTrackRxSource
import Kernel.Proofs.FamilyForkTameReplay

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame TameC KStack SCertX)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive ATrackS (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackS w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → TameC pc op x →
      (∀ sample, ATrackS w C K D J n ((op.eval x sample).apply x) Q) → ATrackS w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotLocal op y) →
      (C → ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → TameC pc op x →
      (∀ sample, ATrackS w C K D J n ((op.eval x sample).apply x) Q) → ATrackS w C K D J (n+1) x Q

variable {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackS.toC (h : ATrackS w C K D J n x Q) : ATrackC w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t ih
  | memory s pub slot _ eq g log st t _ ih =>
    exact .memory s pub (fun c y => (slot c y).page) eq g log st t ih

theorem ATrackS.toP (h : ATrackS w C K D J n x Q) : ATrackTP w C K D J n x Q := h.toC.toP

theorem ATrackS.mono (h : ATrackS w C K D J n x Q) (sub : ∀ p, K' p → K p) :
    ATrackS w C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) t ih
  | memory s pub slot off eq g log st t _ ih =>
    exact .memory s pub slot off eq g log (fun q p v mem hk => st q p v mem (sub p hk)) t ih

theorem ATrackS.bind (h : ATrackS w C K D J n x Q)
    (next : ∀ y, Q y → ATrackS w C K D J k y R) : ATrackS w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub slot off eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub slot off eq g log st t fun sample => ih sample next

theorem ATrackS.weaken (h : ATrackS w C K D J n x Q) (f : ∀ y, Q y → R y) :
    ATrackS w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrackS.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrackS w C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrackS w C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ATrackS.atPc (eq : x.pc = pc) (p : ATrackS w C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrackS w C K D J n x Q := by
  rw [← eq] at p
  exact p

theorem ATrackS.ofStack (h : SCertX n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackS w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site hx g safe tame _ ih =>
    exact .issue site hx g (fun q p v mem hk => away p hk (safe q p v mem)) (tame.tameC _) ih

theorem ATrackS.journal_outside
    (h : ATrackS w C K D (fun a v => Workspace a ∨ J a v) n x Q) :
    ATrackS w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tm _ ih => exact .issue site ip g st tm ih
  | memory site pub slot off ip g logz st tm _ ih =>
    exact .memory site pub slot off ip g
      (fun s p v mem nw => (logz s p v mem nw).resolve_left nw) st tm ih

end Kernel.Proofs.Direct.SlotModel.HighCert
