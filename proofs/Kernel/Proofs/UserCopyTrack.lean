import Kernel.Proofs.NicAdminMacTrackSRead

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def awayEntries (pc : Addr) : Bool :=
  ((pc != FsRun.lm.blockedRetryPc && pc != FsRun.lm.rxCopyEntryPc) &&
  pc != FsRun.lm.copyFromUserPc) && pc != FsRun.lm.copyStrFromUserPc

def CopySite (P : View → Prop) (x : View) : Prop :=
  x.pc ≠ FsRun.lm.blockedRetryPc ∧
  (x.pc = FsRun.lm.rxCopyEntryPc ∨ x.pc = FsRun.lm.copyFromUserPc ∨
    x.pc = FsRun.lm.copyStrFromUserPc → P x)

theorem CopySite.other {P : View → Prop} {x : View} {pc : Addr}
    (ip : x.pc = pc) (other : awayEntries pc = true) : CopySite P x := by
  simp only [awayEntries, Bool.and_eq_true, bne_iff_ne] at other
  unfold CopySite
  rw [ip]
  exact ⟨other.1.1.1,fun hit => (other.2 ((hit.resolve_left other.1.1.2).resolve_left other.1.2)).elim⟩

theorem markStack {pc : Addr} {op : Form} (tm : TameX pc op) (other : awayEntries pc = true) :
    TameX pc op ∧ awayEntries pc = true := ⟨tm,other⟩

theorem markTrack {P : View → Prop} {x : View} {pc : Addr} {T : Prop}
    (ip : x.pc = pc) (tm : T) (other : awayEntries pc = true) :
    T ∧ CopySite P x := ⟨tm,.other ip other⟩

inductive SCertU : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → SCertU 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, InStack (op.eval x sample).write.journal) → (TameX pc op ∧ awayEntries pc = true) →
      (∀ sample, SCertU n ((op.eval x sample).apply x) Q) → SCertU (n+1) x Q

variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem SCertU.bind (h : SCertU n x Q) (next : ∀ y, Q y → SCertU m y R) : SCertU (n+m) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue site hx g safe checkedSite _ ih =>
    rw [Nat.succ_add]
    exact .issue site hx g safe checkedSite fun sample => ih sample next

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.StackCopy (TameX TameC KStack SCertU CopySite)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

section
inductive ATrackUX (P : View → Prop) (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackUX P w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameX pc op ∧ CopySite P x) →
      (∀ sample, ATrackUX P w C K D J n ((op.eval x sample).apply x) Q) → ATrackUX P w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameX pc op ∧ CopySite P x) →
      (∀ sample, ATrackUX P w C K D J n ((op.eval x sample).apply x) Q) → ATrackUX P w C K D J (n+1) x Q

variable {P : View → Prop} {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackUX.bind (h : ATrackUX P w C K D J n x Q)
    (next : ∀ y, Q y → ATrackUX P w C K D J k y R) : ATrackUX P w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub priv eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub priv eq g log st t fun sample => ih sample next

theorem ATrackUX.weaken (h : ATrackUX P w C K D J n x Q) (f : ∀ y, Q y → R y) :
    ATrackUX P w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrackUX.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrackUX P w C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrackUX P w C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ATrackUX.atPc (eq : x.pc = pc) (p : ATrackUX P w C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrackUX P w C K D J n x Q := by
  rw [← eq] at p
  exact p

theorem ATrackUX.ofStack (h : SCertU n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackUX P w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site hx g safe checkedSite _ ih =>
    exact .issue site hx g (fun q p v mem hk => away p hk (safe q p v mem)) ⟨checkedSite.1,.other hx checkedSite.2⟩ ih

end

section
inductive ATrackUC (P : View → Prop) (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackUC P w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameC pc op x ∧ CopySite P x) →
      (∀ sample, ATrackUC P w C K D J n ((op.eval x sample).apply x) Q) → ATrackUC P w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameC pc op x ∧ CopySite P x) →
      (∀ sample, ATrackUC P w C K D J n ((op.eval x sample).apply x) Q) → ATrackUC P w C K D J (n+1) x Q

variable {P : View → Prop} {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackUC.original (h : ATrackUC P w C K D J n x Q) :
    ATrackC w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t.1 ih
  | memory s pub priv eq g log st t _ ih => exact .memory s pub priv eq g log st t.1 ih

theorem ATrackUC.toP (h : ATrackUC P w C K D J n x Q) : ATrackTP w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t.1.tame ih
  | memory s pub priv eq g log st t _ ih => exact .memory s pub priv eq g log st t.1.tame ih

theorem ATrackUX.toC (h : ATrackUX P w C K D J n x Q) : ATrackUC P w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st ⟨t.1.tameC _,t.2⟩ ih
  | memory s pub priv eq g log st t _ ih => exact .memory s pub priv eq g log st ⟨t.1.tameC _,t.2⟩ ih

theorem ATrackUC.bind (h : ATrackUC P w C K D J n x Q)
    (next : ∀ y, Q y → ATrackUC P w C K D J k y R) : ATrackUC P w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub priv eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub priv eq g log st t fun sample => ih sample next

theorem ATrackUC.weaken (h : ATrackUC P w C K D J n x Q) (f : ∀ y, Q y → R y) :
    ATrackUC P w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrackUC.ofStack (h : SCertU n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackUC P w C K D J n x Q :=
  (ATrackUX.ofStack h away).toC

theorem ATrackUC.keep (h : ATrackUC P w C K D J n x Q) :
    ATrackUC P w C K D J n x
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

end

section
inductive ATrackUS (P : View → Prop) (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ATrackUS P w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameC pc op x ∧ CopySite P x) →
      (∀ sample, ATrackUS P w C K D J n ((op.eval x sample).apply x) Q) → ATrackUS P w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotLocal op y) →
      (C → ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameC pc op x ∧ CopySite P x) →
      (∀ sample, ATrackUS P w C K D J n ((op.eval x sample).apply x) Q) → ATrackUS P w C K D J (n+1) x Q

variable {P : View → Prop} {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ATrackUS.original (h : ATrackUS P w C K D J n x Q) :
    ATrackS w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t.1 ih
  | memory s pub slot off eq g log st t _ ih => exact .memory s pub slot off eq g log st t.1 ih

theorem ATrackUS.toC (h : ATrackUS P w C K D J n x Q) : ATrackUC P w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t ih
  | memory s pub slot _ eq g log st t _ ih =>
    exact .memory s pub (fun c y => (slot c y).page) eq g log st t ih

theorem ATrackUS.toP (h : ATrackUS P w C K D J n x Q) : ATrackTP w C K D J n x Q := h.toC.toP

theorem ATrackUS.bind (h : ATrackUS P w C K D J n x Q)
    (next : ∀ y, Q y → ATrackUS P w C K D J k y R) : ATrackUS P w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub slot off eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub slot off eq g log st t fun sample => ih sample next

theorem ATrackUS.weaken (h : ATrackUS P w C K D J n x Q) (f : ∀ y, Q y → R y) :
    ATrackUS P w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem ATrackUS.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → ATrackUS P w C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    ATrackUS P w C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ATrackUS.atPc (eq : x.pc = pc) (p : ATrackUS P w C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    ATrackUS P w C K D J n x Q := by
  rw [← eq] at p
  exact p

theorem ATrackUS.ofStack (h : SCertU n x Q) (away : ∀ p, K p → ¬ KStack p) :
    ATrackUS P w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site hx g safe checkedSite _ ih =>
    exact .issue site hx g (fun q p v mem hk => away p hk (safe q p v mem)) ⟨checkedSite.1.tameC _,.other hx checkedSite.2⟩ ih

theorem ATrackUS.journal_outside
    (h : ATrackUS P w C K D (fun a v => Workspace a ∨ J a v) n x Q) :
    ATrackUS P w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tm _ ih => exact .issue site ip g st tm ih
  | memory site pub slot off ip g logz st tm _ ih =>
    exact .memory site pub slot off ip g
      (fun s p v mem nw => (logz s p v mem nw).resolve_left nw) st tm ih

theorem ATrackUS.issueX {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : SlotModel.Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameX pc op ∧ CopySite P x)
    (cont : ∀ sample, ATrackUS P w C K D J n ((op.eval x sample).apply x) Q) :
    ATrackUS P w C K D J (n+1) x Q :=
  .issue site ip g st ⟨t.1.tameC x,t.2⟩ cont

theorem ATrackUS.memoryOp {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site D pc op) (pub : Direct.HighCert.Public w op) (priv : C → ∀ y, SlotOp op y)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameC pc op x ∧ CopySite P x)
    (cont : ∀ sample, ATrackUS P w C K D J n ((op.eval x sample).apply x) Q) :
    ATrackUS P w C K D J (n+1) x Q :=
  .memory site pub (fun c y => (priv c y).1) (fun c => (priv c x).2) ip g log st t cont

theorem ATrackUS.memoryOpX {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site D pc op) (pub : Direct.HighCert.Public w op) (priv : C → ∀ y, SlotOp op y)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameX pc op ∧ CopySite P x)
    (cont : ∀ sample, ATrackUS P w C K D J n ((op.eval x sample).apply x) Q) :
    ATrackUS P w C K D J (n+1) x Q :=
  ATrackUS.memoryOp site pub priv ip g log st ⟨t.1.tameC x,t.2⟩ cont

theorem ATrackUS.self (h : ATrackUS P w C K D J n x Q) : ATrackUS P w C K D J n x Q := h

theorem ATrackUS.keep (h : ATrackUS P w C K D J n x Q) :
    ATrackUS P w C K D J n x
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
  | @memory _ z _ _ op site pub slot off ip g logz st tm _ ih =>
    refine .memory site pub slot off ip g logz st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

end

end Kernel.Proofs.Direct.SlotModel.HighCert
