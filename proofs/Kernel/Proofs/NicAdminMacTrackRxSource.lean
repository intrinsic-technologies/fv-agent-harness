import Kernel.Proofs.NicAdminMacTrackRxCheck

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

def RxOutAt (rdx : Addr) : Prop :=
  ¬ (enaRxBufBase ≤ rdx.toNat ∧ rdx.toNat < enaRxBufBase + enaRxBufPoolSize)

def RxSiteAt (pc : Addr) (x : View) : Prop :=
  pc ≠ FsRun.lm.rxCopyEntryPc ∨ RxOutAt x.regs[2]

def TameC (pc : Addr) (op : Form) (x : View) : Prop :=
  Tame pc op ∧ RxSiteAt pc x

theorem TameX.tameC {pc : Addr} {op : Form} (h : TameX pc op) (x : View) : TameC pc op x :=
  ⟨h.1,.inl h.2⟩

theorem TameC.tame {pc : Addr} {op : Form} {x : View} (h : TameC pc op x) : Tame pc op := h.1

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame TameX TameC KStack SCertX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive ATrackC (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackC w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → TameC pc op x →
      (∀ sample, ATrackC w C K D J n ((op.eval x sample).apply x) Q) → ATrackC w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → TameC pc op x →
      (∀ sample, ATrackC w C K D J n ((op.eval x sample).apply x) Q) → ATrackC w C K D J (n+1) x Q

variable {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackC.toP (h : ATrackC w C K D J n x Q) : ATrackTP w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t.tame ih
  | memory s pub priv eq g log st t _ ih => exact .memory s pub priv eq g log st t.tame ih

theorem ATrackX.toC (h : ATrackX w C K D J n x Q) : ATrackC w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st (t.tameC _) ih
  | memory s pub priv eq g log st t _ ih => exact .memory s pub priv eq g log st (t.tameC _) ih

theorem ATrackC.mono (h : ATrackC w C K D J n x Q) (sub : ∀ p, K' p → K p) :
    ATrackC w C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) t ih
  | memory s pub priv eq g log st t _ ih =>
    exact .memory s pub priv eq g log (fun q p v mem hk => st q p v mem (sub p hk)) t ih

theorem ATrackC.bind (h : ATrackC w C K D J n x Q)
    (next : ∀ y, Q y → ATrackC w C K D J k y R) : ATrackC w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub priv eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub priv eq g log st t fun sample => ih sample next

theorem ATrackC.weaken (h : ATrackC w C K D J n x Q) (f : ∀ y, Q y → R y) :
    ATrackC w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrackC.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrackC w C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrackC w C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ATrackC.atPc (eq : x.pc = pc) (p : ATrackC w C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrackC w C K D J n x Q := by
  rw [← eq] at p
  exact p

theorem ATrackC.ofStack (h : SCertX n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackC w C K D J n x Q :=
  (ATrackX.ofStack h away).toC

theorem ATrackC.journal_outside
    (h : ATrackC w C K D (fun a v => Workspace a ∨ J a v) n x Q) :
    ATrackC w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tm _ ih => exact .issue site ip g st tm ih
  | memory site pub priv ip g logz st tm _ ih =>
    exact .memory site pub priv ip g (fun s p v mem nw => (logz s p v mem nw).resolve_left nw)
      st tm ih

end Kernel.Proofs.Direct.SlotModel.HighCert
