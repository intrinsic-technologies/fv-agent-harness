import Kernel.Proofs.FamilyForkTamePage
import Kernel.Proofs.FamilyForkTameChild
import Kernel.Proofs.FamilyForkTameSingle
import Kernel.Proofs.UserCopyNoPlan

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.SlotModel.StackCopy (tame_auto mxField_rfl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem markU (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310 || pc == 0x205b90 || pc == 0x205970 || pc == 0x205db0) = false)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    CopyGuard.ScanMark pc op := by
  simp only [Bool.or_eq_false_iff] at ok
  apply CopyGuard.scanStamp pc op (Kernel.Proofs.Registry.PC.Mx.mark pc op site ok.1.1.1 stable)
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨ok.1.1.2,ok.1.2⟩,ok.2⟩

theorem inByte {bytes : List UInt8}
    (enc : Encoded KernelLinkMap.pinned.copyFromUserPc bytes)
    (h : 0 < bytes.length) : bytes[0]? = some 0x55 := by
  have first := congrArg (fun bs : List UInt8 => bs[0]?) enc.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using h :
    0 < (List.range bytes.length).length),List.getElem_range,Option.map_some] at first
  exact first.symm.trans (by decide +kernel)

theorem strByte {bytes : List UInt8}
    (enc : Encoded KernelLinkMap.pinned.copyStrFromUserPc bytes)
    (h : 0 < bytes.length) : bytes[0]? = some 0x55 := by
  have first := congrArg (fun bs : List UInt8 => bs[0]?) enc.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using h :
    0 < (List.range bytes.length).length),List.getElem_range,Option.map_some] at first
  exact first.symm.trans (by decide +kernel)

theorem stampSiteU {pc : Kernel.Proofs.Direct.Addr} {op : Kernel.Proofs.Direct.Form}
    (site : SlotModel.Site pc op)
    (first : (match op.bytes with | b :: _ => b != 0x55 | [] => false) = true)
    (book : (fun s => Kernel.Proofs.Direct.SlotModel.StackCopy.mxField (op.book s)) =
      Kernel.Proofs.Direct.SlotModel.StackCopy.mxField)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    CopyGuard.ScanMark pc op :=
  by
    refine ⟨stampSite site first book stable,?_⟩
    have miss : (∀ {bs : List UInt8}, Encoded pc bs → 0 < bs.length → bs[0]? = some 0x55) → False := by
      intro starts
      have enc := site.bytes
      cases hb : op.bytes with
      | nil => rw [hb] at first; exact Bool.false_ne_true first
      | cons b rest =>
        rw [hb] at first enc
        have eq := starts enc (by simp)
        simp at eq
        subst b
        exact Bool.false_ne_true first
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact miss rxByte
    · rintro rfl
      exact miss inByte
    · rintro rfl
      exact miss strByte

abbrev TCertU := LoaderBoundary.AvoidCert ForkSet CopyGuard.ScanMark

end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive ForkTrackU (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (K : Addr → Prop) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → ForkTrackU w C D J K 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → (pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ CopyGuard.NoEntry pc) →
      (∀ s, (op.book s).MXCSR = s.MXCSR) → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ForkTrackU w C D J K n ((op.eval x sample).apply x) Q) →
      ForkTrackU w C D J K (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → Public w op → (C → ∀ y, ForkTame.SlotLocal op y) →
      (pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ CopyGuard.NoEntry pc) → (∀ s, (op.book s).MXCSR = s.MXCSR) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ K p) →
      (∀ sample, ForkTrackU w C D J K n ((op.eval x sample).apply x) Q) →
      ForkTrackU w C D J K (n+1) x Q

abbrev FTrackKU (w : InitialWorld) (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop :=
  ForkTrackU w C D J ForkKT

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K P : Addr → Prop} {n k : Nat} {x : View} {pc : Addr} {Q R : View → Prop}

theorem ForkTrackU.bind (h : ForkTrackU w C D J K n x Q) (next : ∀ y, Q y → ForkTrackU w C D J K k y R) :
    ForkTrackU w C D J K (n+k) x R := by
  induction h with
  | done p => simpa using next _ p
  | issue site skip mx eq g st _ ih =>
    rw [Nat.add_right_comm]
    exact .issue site skip mx eq g st (fun sample => ih sample next)
  | memory site pub priv skip mx eq g log st _ ih =>
    rw [Nat.add_right_comm]
    exact .memory site pub priv skip mx eq g log st (fun sample => ih sample next)

theorem ForkTrackU.weaken (h : ForkTrackU w C D J K n x Q) (f : ∀ y, Q y → R y) :
    ForkTrackU w C D J K n x R := by
  simpa using h.bind (k := 0) (fun y q => .done (f y q))

theorem ForkTrackU.ofAvoid
    (h : AvoidCert ForkP CopyGuard.ScanMark n x Q)
    (sub : ∀ p, K p → ForkKT p) : ForkTrackU w C D J K n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    exact .issue site.site.original.site ⟨site.site.skip,site.other⟩ site.site.original.stable ip g
      (fun q p v mem hk => ForkKT.avoids (safe q) p v mem (sub p hk)) ih

theorem FTrackKU.ofAvoid (h : Kernel.Proofs.Direct.SlotModel.ForkTame.TCertU n x Q) : FTrackKU w C D J n x Q :=
  ForkTrackU.ofAvoid h fun _ hp => hp

theorem FTrackKU.done {x : View} {Q : View → Prop} (h : Q x) : FTrackKU w C D J 0 x Q := ForkTrackU.done h

theorem FTrackKU.bind (h : FTrackKU w C D J n x Q) (next : ∀ y, Q y → FTrackKU w C D J k y R) :
    FTrackKU w C D J (n+k) x R :=
  ForkTrackU.bind h next

theorem FTrackKU.weaken (h : FTrackKU w C D J n x Q) (f : ∀ y, Q y → R y) : FTrackKU w C D J n x R :=
  ForkTrackU.weaken h f

theorem FTrackKU.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → FTrackKU w C D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    FTrackKU w C D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact ForkTrackU.done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem FTrackKU.atPc (eq : x.pc = pc) (p : FTrackKU w C D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    FTrackKU w C D J n x Q := by
  rw [← eq] at p
  exact p

theorem ForkTrackU.ofAvoidGen
    (h : AvoidCert P CopyGuard.ScanMark n x Q)
    (sub : ∀ p, K p → P p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p) : ForkTrackU w C D J K n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip g safe _ ih =>
    refine .issue site.site.original.site ⟨site.site.skip,site.other⟩ site.site.original.stable ip g ?_ ih
    intro q p v mem hk
    rcases sub p hk with hp | mac | flag
    · exact (safe q).2 p v mem hp
    · exact ((safe q).1 p v mem).1 mac
    · exact ((safe q).1 p v mem).2 flag

end Kernel.Proofs.Direct.SlotModel.HighCert
