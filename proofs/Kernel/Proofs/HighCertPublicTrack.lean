import Kernel.Proofs.SysTransitionTameReads
import Kernel.Proofs.SysTransitionRamfsTame

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy (Tame KStack SCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive ATrackTP (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackTP w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → Tame pc op →
      (∀ sample, ATrackTP w C K D J n ((op.eval x sample).apply x) Q) → ATrackTP w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → Tame pc op →
      (∀ sample, ATrackTP w C K D J n ((op.eval x sample).apply x) Q) → ATrackTP w C K D J (n+1) x Q

variable {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackTP.mono (h : ATrackTP w C K D J n x Q) (sub : ∀ p, K' p → K p) :
    ATrackTP w C K' D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g (fun q p v mem hk => st q p v mem (sub p hk)) t ih
  | memory s pub priv eq g log st t _ ih =>
    exact .memory s pub priv eq g log (fun q p v mem hk => st q p v mem (sub p hk)) t ih

theorem ATrackTP.bind (h : ATrackTP w C K D J n x Q)
    (next : ∀ y, Q y → ATrackTP w C K D J k y R) : ATrackTP w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub priv eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub priv eq g log st t fun sample => ih sample next

theorem ATrackTP.weaken (h : ATrackTP w C K D J n x Q) (f : ∀ y, Q y → R y) :
    ATrackTP w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrackTP.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrackTP w C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrackTP w C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ATrackTP.atPc (eq : x.pc = pc) (p : ATrackTP w C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrackTP w C K D J n x Q := by
  rw [← eq] at p
  exact p

theorem ATrackTP.ofStack (h : SCert n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackTP w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site hx g safe tame _ ih =>
    exact .issue site hx g (fun q p v mem hk => away p hk (safe q p v mem)) tame ih

theorem ATrackTP.keep (h : ATrackTP w C K D J n x Q) :
    ATrackTP w C K D J n x
      (fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) := by
  induction h with
  | done p => exact .done ⟨p,fun _ hp => hp⟩
  | @issue _ z _ _ op site ip g st tm _ ih =>
    refine .issue site ip g st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp
  | @memory _ z _ _ op site pub priv ip g logz st tm _ ih =>
    refine .memory site pub priv ip g logz st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

theorem ATrackTP.journal_outside
    (h : ATrackTP w C K D (fun a v => Workspace a ∨ J a v) n x Q) :
    ATrackTP w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tm _ ih => exact .issue site ip g st tm ih
  | memory site pub priv ip g logz st tm _ ih =>
    exact .memory site pub priv ip g (fun s p v mem nw => (logz s p v mem nw).resolve_left nw)
      st tm ih

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n : Nat} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {x : View}

variable [Kernel.Proofs.NetworkConfig]

theorem ATrackTP.trapCodeR (h : HighCert.ATrackTP w C K D J n x Q) :
    TrapCode D J w e sig (TameKcR C K e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    refine .step o ((Direct.HighCert.Public.direct site.stable).atView o.stable) t.1
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.2⟩,fun _ => trap_readsDirect step site⟩)
      ip g fun sample _ => ih sample
  | @memory n z _ pc op site pub priv ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    refine .step o (pub.atView site.stable) t.1
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => priv c _⟩)
      ip g fun sample _ => ih sample

end Kernel.Proofs.Direct.SlotModel.SysTransition
