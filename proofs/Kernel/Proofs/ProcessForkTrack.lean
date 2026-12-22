import Kernel.Proofs.FamilyForkTamePage
import Kernel.Proofs.FamilyForkTameChild
import Kernel.Proofs.FamilyForkTameSingle
import Kernel.Proofs.ProcessFilesOther

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open ProcessFiles (Before)
open ProcessFiles.Ordinary (OtherSite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem markF (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310 || pc == 0x205b90 || pc == 0x200cae) = false)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    OtherSite pc op := by
  have both := Bool.or_eq_false_iff.mp ok
  have orig := mark pc op site both.1 stable
  refine ⟨orig.toSite,orig.other,?_⟩
  rintro rfl
  exact Bool.false_ne_true both.2.symm

private def missesCmp : List UInt8 → Bool
  | [] => false
  | [b] => b != 0x41
  | b :: c :: _ => b != 0x41 || c != 0x83

private theorem cmpByte {bytes : List UInt8} (enc : Encoded 0x200cae bytes) :
    missesCmp bytes = false := by
  have byte (i : Nat) (hi : i < bytes.length) :
      bytes[i]? = some (pinnedByte ((0x200cae#64).toNat - 0x1ff000 + i)) := by
    have eq := congrArg (fun bs : List UInt8 => bs[i]?) enc.2.2
    rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi :
      i < (List.range bytes.length).length),List.getElem_range,Option.map_some] at eq
    exact eq.symm
  cases bytes with
  | nil => rfl
  | cons b bs =>
    have one : (b :: bs)[0]? = some 0x41 := (byte 0 (by simp)).trans (by decide +kernel)
    simp at one
    subst b
    cases bs with
    | nil => rfl
    | cons c tail =>
      have two : (0x41 :: c :: tail)[1]? = some 0x83 :=
        (byte 1 (by simp)).trans (by decide +kernel)
      simp at two
      subst c
      rfl

theorem stampSiteF {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (check : ((match op.bytes with | b :: _ => b != 0x55 | [] => false) &&
      missesCmp op.bytes) = true)
    (book : (fun s => StackCopy.mxField (op.book s)) = StackCopy.mxField)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    OtherSite pc op := by
  have both := Bool.and_eq_true_iff.mp check
  have orig := stampSiteRX site both.1 book stable
  refine ⟨orig.toSite,orig.other,?_⟩
  rintro rfl
  exact Bool.false_ne_true ((cmpByte site.bytes).symm.trans both.2)

abbrev TCertF := LoaderBoundary.AvoidCert ForkSet OtherSite

end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive ForkTrackF (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (K : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ForkTrackF w C D J K 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → (pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ ProcessFiles.Before pc) →
      (∀ s, (op.book s).MXCSR = s.MXCSR) → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ForkTrackF w C D J K n ((op.eval x sample).apply x) Q) →
      ForkTrackF w C D J K (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, ForkTame.SlotLocal op y) →
      (pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ ProcessFiles.Before pc) → (∀ s, (op.book s).MXCSR = s.MXCSR) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ForkTrackF w C D J K n ((op.eval x sample).apply x) Q) →
      ForkTrackF w C D J K (n+1) x Q

abbrev FTrackKF (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop :=
  ForkTrackF w C D J ForkKT

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K P : Addr → Prop} {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ForkTrackF.bind (h : ForkTrackF w C D J K n x Q) (next : ∀ y, Q y → ForkTrackF w C D J K k y R) :
    ForkTrackF w C D J K (n+k) x R := by
  induction h with
  | done p => simpa using next _ p
  | issue site skip mx eq g st _ ih =>
    rw [Nat.add_right_comm]
    exact .issue site skip mx eq g st (fun sample => ih sample next)
  | memory site pub priv skip mx eq g log st _ ih =>
    rw [Nat.add_right_comm]
    exact .memory site pub priv skip mx eq g log st (fun sample => ih sample next)

theorem ForkTrackF.weaken (h : ForkTrackF w C D J K n x Q) (f : ∀ y, Q y → R y) :
    ForkTrackF w C D J K n x R := by
  simpa using h.bind (k := 0) (fun y q => .done (f y q))

theorem ForkTrackF.ofAvoid
    (h : AvoidCert ForkP ProcessFiles.Ordinary.OtherSite n x Q)
    (sub : ∀ p, K p → ForkKT p) : ForkTrackF w C D J K n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    exact .issue site.1.original.site ⟨site.1.skip,site.2⟩ site.1.original.stable ip g
      (fun q p v mem hk => ForkKT.avoids (safe q) p v mem (sub p hk)) ih

theorem FTrackKF.ofAvoid (h : Kernel.Proofs.Direct.SlotModel.ForkTame.TCertF n x Q) : FTrackKF w C D J n x Q :=
  ForkTrackF.ofAvoid h fun _ hp => hp

theorem FTrackKF.done {x : View} {Q : View → Prop} (h : Q x) : FTrackKF w C D J 0 x Q := ForkTrackF.done h

theorem FTrackKF.bind (h : FTrackKF w C D J n x Q) (next : ∀ y, Q y → FTrackKF w C D J k y R) :
    FTrackKF w C D J (n+k) x R :=
  ForkTrackF.bind h next

theorem FTrackKF.weaken (h : FTrackKF w C D J n x Q) (f : ∀ y, Q y → R y) : FTrackKF w C D J n x R :=
  ForkTrackF.weaken h f

theorem FTrackKF.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FTrackKF w C D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FTrackKF w C D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact ForkTrackF.done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem FTrackKF.atPc (eq : x.pc = pc) (p : FTrackKF w C D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FTrackKF w C D J n x Q := by
  rw [← eq] at p
  exact p

theorem ForkTrackF.ofAvoidGen
    (h : AvoidCert P ProcessFiles.Ordinary.OtherSite n x Q)
    (sub : ∀ p, K p → P p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p) : ForkTrackF w C D J K n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    refine .issue site.1.original.site ⟨site.1.skip,site.2⟩ site.1.original.stable ip g ?_ ih
    intro q p v mem hk
    rcases sub p hk with hp | mac | flag
    · exact (safe q).2 p v mem hp
    · exact ((safe q).1 p v mem).1 mac
    · exact ((safe q).1 p v mem).2 flag

end Kernel.Proofs.Direct.SlotModel.HighCert
