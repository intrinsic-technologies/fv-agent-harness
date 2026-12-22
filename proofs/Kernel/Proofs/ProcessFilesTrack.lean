import Kernel.Proofs.UserCopyTrackFollowKernel
import Kernel.Proofs.ProcessFilesOther

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Files
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def awayEntries (pc : Addr) : Bool := pc != 0x200cae

def CopySite (_ : View → Prop) (x : View) : Prop := x.pc ≠ 0x200cae

theorem CopySite.other {P : View → Prop} {x : View} {pc : Addr}
    (ip : x.pc = pc) (other : awayEntries pc = true) : CopySite P x := by
  unfold CopySite
  rw [ip]
  exact bne_iff_ne.mp other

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

end Kernel.Proofs.Direct.SlotModel.StackCopy.Files

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.StackCopy (TameX TameC KStack)
open Kernel.Proofs.Direct.SlotModel.StackCopy.Files (SCertU CopySite)
open Kernel.Proofs.Direct.SlotModel.ForkTame (ServiceByte SlotLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

inductive FileTrack (P : View → Prop) (w : InitialWorld) (C : Prop) (K D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → FileTrack P w C K D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameC pc op x ∧ CopySite P x) →
      (∀ sample, FileTrack P w C K D J n ((op.eval x sample).apply x) Q) → FileTrack P w C K D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Direct.HighCert.Public w op → (C → ∀ y, SlotLocal op y) →
      (C → ∀ sample q v, (q,v) ∈ (op.eval x sample).write.journal → ¬ ServiceByte q) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) → (TameC pc op x ∧ CopySite P x) →
      (∀ sample, FileTrack P w C K D J n ((op.eval x sample).apply x) Q) → FileTrack P w C K D J (n+1) x Q

variable {P : View → Prop} {w : InitialWorld} {C : Prop} {K K' D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem FileTrack.original (h : FileTrack P w C K D J n x Q) :
    ATrackS w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g st t _ ih => exact .issue s eq g st t.1 ih
  | memory s pub slot off eq g log st t _ ih => exact .memory s pub slot off eq g log st t.1 ih

theorem FileTrack.bind (h : FileTrack P w C K D J n x Q)
    (next : ∀ y, Q y → FileTrack P w C K D J k y R) : FileTrack P w C K D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g st t _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g st t fun sample => ih sample next
  | memory s pub slot off eq g log st t _ ih =>
    rw [Nat.succ_add]
    exact .memory s pub slot off eq g log st t fun sample => ih sample next

theorem FileTrack.weaken (h : FileTrack P w C K D J n x Q) (f : ∀ y, Q y → R y) :
    FileTrack P w C K D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem FileTrack.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FileTrack P w C K D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FileTrack P w C K D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem FileTrack.atPc (eq : x.pc = pc) (p : FileTrack P w C K D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FileTrack P w C K D J n x Q := by
  rw [← eq] at p
  exact p

theorem FileTrack.ofStack (h : SCertU n x Q) (away : ∀ p, K p → ¬ KStack p) :
    FileTrack P w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site hx g safe checkedSite _ ih =>
    exact .issue site hx g (fun q p v mem hk => away p hk (safe q p v mem)) ⟨checkedSite.1.tameC _,.other hx checkedSite.2⟩ ih

theorem FileTrack.journal_outside
    (h : FileTrack P w C K D (fun a v => Workspace a ∨ J a v) n x Q) :
    FileTrack P w C K D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g st tm _ ih => exact .issue site ip g st tm ih
  | memory site pub slot off ip g logz st tm _ ih =>
    exact .memory site pub slot off ip g
      (fun s p v mem nw => (logz s p v mem nw).resolve_left nw) st tm ih

theorem FileTrack.issueX {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : SlotModel.Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameX pc op ∧ CopySite P x)
    (cont : ∀ sample, FileTrack P w C K D J n ((op.eval x sample).apply x) Q) :
    FileTrack P w C K D J (n+1) x Q :=
  .issue site ip g st ⟨t.1.tameC x,t.2⟩ cont

theorem FileTrack.memoryOp {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site D pc op) (pub : Direct.HighCert.Public w op) (priv : C → ∀ y, SlotOp op y)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameC pc op x ∧ CopySite P x)
    (cont : ∀ sample, FileTrack P w C K D J n ((op.eval x sample).apply x) Q) :
    FileTrack P w C K D J (n+1) x Q :=
  .memory site pub (fun c y => (priv c y).1) (fun c => (priv c x).2) ip g log st t cont

theorem FileTrack.memoryOpX {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site D pc op) (pub : Direct.HighCert.Public w op) (priv : C → ∀ y, SlotOp op y)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (st : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) (t : TameX pc op ∧ CopySite P x)
    (cont : ∀ sample, FileTrack P w C K D J n ((op.eval x sample).apply x) Q) :
    FileTrack P w C K D J (n+1) x Q :=
  FileTrack.memoryOp site pub priv ip g log st ⟨t.1.tameC x,t.2⟩ cont

theorem FileTrack.self (h : FileTrack P w C K D J n x Q) : FileTrack P w C K D J n x Q := h

theorem FileTrack.keep (h : FileTrack P w C K D J n x Q) :
    FileTrack P w C K D J n x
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

theorem FileTrack.cut {m : Nat} (h : FileTrack P w C K D J (m+1) x Q) :
    FileTrack P w C K D J 1 x (fun z => FileTrack P w C K D J m z Q) := by
  cases h with
  | issue site eq g st t cont => exact .issue site eq g st t fun s => .done (cont s)
  | memory site pub slot off eq g log st t cont =>
    exact .memory site pub slot off eq g log st t fun s => .done (cont s)

theorem FileTrack.miss {m : Nat} (h : FileTrack P w C K D J (m+1) x Q) : x.pc ≠ 0x200cae := by
  cases h with
  | issue _ _ _ _ tm _ => exact tm.2
  | memory _ _ _ _ _ _ _ _ tm _ => exact tm.2

end Kernel.Proofs.Direct.SlotModel.HighCert
