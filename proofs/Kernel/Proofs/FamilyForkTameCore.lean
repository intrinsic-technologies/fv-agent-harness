import Kernel.Proofs.FamilyForkTameReplay
import Kernel.Proofs.RegistryPCJournal

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false

structure Stamped (pc : Addr) (op : Form) : Prop extends
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed pc op where
  other : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc

theorem mark (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : ((pc == 0x202310) || (pc == 0x205b90)) = false)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) : Stamped pc op := by
  have both := Bool.or_eq_false_iff.mp ok
  refine ⟨Kernel.Proofs.Registry.PC.Mx.mark pc op site both.1 stable,?_⟩
  intro eq
  change pc = 0x205b90 at eq
  have bad := both.2
  rw [eq] at bad
  contradiction

def Passive (p : Addr) : Prop :=
  Window 0x20d1f0 4 p ∨ (Window 0x20d200 8 p ∨ Window 0x629968 16 p) ∨
    Window 0x62a988 16 p ∨ Window 0x62a9e0 2 p

theorem Passive.zone {p : Addr} (h : Passive p) :
    (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x20d1f4) ∨
    (0x20d200 ≤ p.toNat ∧ p.toNat < 0x20d208) ∨
    (0x629968 ≤ p.toNat ∧ p.toNat < 0x62a9e2) := by
  unfold Passive Window at h
  omega

def ForkSet (p : Addr) : Prop :=
  Kernel.Proofs.Registry.PC.Journal.kept p ∨ Window 0x20d1f4 4 p ∨ Passive p

abbrev TCert := AvoidCert ForkSet Stamped

theorem empty (_ : Sample) : Avoids ForkSet [] := .nil

theorem TCert.silent {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (silent : ∀ s, Avoids ForkSet (op.eval x s).write.journal)
    (site : Stamped pc op) (ip : x.pc = pc)
    (ok : op.guard x) (next : ∀ s, TCert n ((op.eval x s).apply x) Q) : TCert (n+1) x Q :=
  .issue site ip ok silent next

theorem TCert.done {x : View} {Q : View → Prop} (h : Q x) : TCert 0 x Q := AvoidCert.done h

section
variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem TCert.bind (h : TCert n x Q) (next : ∀ y, Q y → TCert m y R) : TCert (n+m) x R :=
  AvoidCert.bind h next

theorem TCert.weaken (h : TCert n x Q) (f : ∀ y, Q y → R y) : TCert n x R :=
  AvoidCert.weaken h f

theorem above {a : Addr} {k : Nat} {v : BitVec k}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x1240000) :
    Avoids ForkSet (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Window at hp
    rcases hit with (role | files) | pid | passive
    · have := Kernel.Proofs.Registry.role_below role
      omega
    · have := Kernel.Proofs.Registry.file_bounds files
      omega
    · unfold Window at pid
      omega
    · have := passive.zone
      omega
end

end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ForkP := Kernel.Proofs.Direct.SlotModel.ForkTame.ForkSet

def ForkKT (p : Addr) : Prop := ForkP p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p

theorem ForkKT.avoids {xs : List (Addr × UInt8)} (h : Avoids ForkP xs) :
    ∀ p v, (p,v) ∈ xs → ¬ ForkKT p := by
  rintro p v mem (k | mac | flag)
  · exact h.2 p v mem k
  · exact (h.1 p v mem).1 mac
  · exact (h.1 p v mem).2 flag

inductive ForkTrack (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (K : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ForkTrack w C D J K 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → (pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ pc ≠ KernelLinkMap.pinned.rxCopyEntryPc) →
      (∀ s, (op.book s).MXCSR = s.MXCSR) → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ForkTrack w C D J K n ((op.eval x sample).apply x) Q) →
      ForkTrack w C D J K (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, ForkTame.SlotLocal op y) →
      (pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ pc ≠ KernelLinkMap.pinned.rxCopyEntryPc) → (∀ s, (op.book s).MXCSR = s.MXCSR) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ForkTrack w C D J K n ((op.eval x sample).apply x) Q) →
      ForkTrack w C D J K (n+1) x Q

abbrev FTrackK (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop :=
  ForkTrack w C D J ForkKT

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K : Addr → Prop} {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ForkTrack.bind (h : ForkTrack w C D J K n x Q) (next : ∀ y, Q y → ForkTrack w C D J K k y R) :
    ForkTrack w C D J K (n+k) x R := by
  induction h with
  | done p => simpa using next _ p
  | issue site skip mx eq g st _ ih =>
    rw [Nat.add_right_comm]
    exact .issue site skip mx eq g st (fun sample => ih sample next)
  | memory site pub priv skip mx eq g log st _ ih =>
    rw [Nat.add_right_comm]
    exact .memory site pub priv skip mx eq g log st (fun sample => ih sample next)

theorem ForkTrack.weaken (h : ForkTrack w C D J K n x Q) (f : ∀ y, Q y → R y) :
    ForkTrack w C D J K n x R := by
  simpa using h.bind (k := 0) (fun y q => .done (f y q))

theorem ForkTrack.ofAvoid
    (h : AvoidCert ForkP Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped n x Q)
    (sub : ∀ p, K p → ForkKT p) : ForkTrack w C D J K n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    exact .issue site.original.site ⟨site.skip,site.other⟩ site.original.stable ip g
      (fun q p v mem hk => ForkKT.avoids (safe q) p v mem (sub p hk)) ih

theorem FTrackK.ofAvoid (h : Kernel.Proofs.Direct.SlotModel.ForkTame.TCert n x Q) : FTrackK w C D J n x Q :=
  ForkTrack.ofAvoid h fun _ hp => hp

theorem FTrackK.done {x : View} {Q : View → Prop} (h : Q x) : FTrackK w C D J 0 x Q := ForkTrack.done h

theorem FTrackK.bind (h : FTrackK w C D J n x Q) (next : ∀ y, Q y → FTrackK w C D J k y R) :
    FTrackK w C D J (n+k) x R :=
  ForkTrack.bind h next

theorem FTrackK.weaken (h : FTrackK w C D J n x Q) (f : ∀ y, Q y → R y) : FTrackK w C D J n x R :=
  ForkTrack.weaken h f

theorem FTrackK.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FTrackK w C D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FTrackK w C D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact ForkTrack.done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem FTrackK.atPc (eq : x.pc = pc) (p : FTrackK w C D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FTrackK w C D J n x Q := by
  rw [← eq] at p
  exact p

end Kernel.Proofs.Direct.SlotModel.HighCert
