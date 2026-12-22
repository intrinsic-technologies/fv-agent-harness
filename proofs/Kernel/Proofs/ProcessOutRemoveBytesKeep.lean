import Kernel.Proofs.ProcessOutRemoveBytesSpec
import Kernel.Proofs.ProcessOutRemoveSurvive
import Kernel.Proofs.ProcessOutRemoveWalk

namespace Kernel.Proofs.Direct.ProcessOutside.Remove
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView Kernel.Proofs.Registry.PC
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (Avoids)
open NetRun.DenialVisit (Widen)
open SlotModel.FsRun.Paths.Remove (putRam)
open SlotModel.FsRecovery.Inode (output)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Payload (u : Files.Inode) (p : Addr) : Prop :=
  Window (0x222ae0 + 8296 * u.val) 16 p ∨ Window (0x222ae0 + 8296 * u.val + 104) 8192 p

def Covers (P : Addr → Prop) (m : Ram) : Prop :=
  ∀ u : Files.Inode, 0 < Files.size m u → ∀ p, Payload u p → P p

structure Scope (P : Addr → Prop) : Prop where
  input : ∀ p, P p → Inputs p
  journal : ∀ p, Journal.kept p → P p

def Link (i : Nat) (p : Addr) : Prop :=
  Widen Journal.kept p ∨ Window 0x222ae0 0x206800 p ∧ ¬ Window ((inodeAddr i).toNat + 28) 4 p

def Detach (i : Nat) (p : Addr) : Prop :=
  Widen Journal.kept p ∨ Window 0x222ae0 0x206800 p ∧ ¬ Window ((inodeAddr i).toNat + 24) 8 p

def Release (m : Ram) (i : Nat) (p : Addr) : Prop :=
  Detach i p ∧ PutKeptIntact (putRam m i) i p

abbrev LinkCert (i : Nat) := Avoid.OtherCert (Link i)
abbrev DetachCert (i : Nat) := Avoid.OtherCert (Detach i)
abbrev ReleaseCert (m : Ram) (i : Nat) := Avoid.OtherCert (Release m i)

variable {m : Ram} {i n : Nat} {p : Addr} {u : Files.Inode} {x : View} {Q : View → Prop}

theorem Payload.slot (hp : Payload u p) : Window (inodeAddr u.val).toNat 8296 p := by
  rw [inodeAddr_toNat u.isLt]
  unfold Payload Window at hp
  unfold Window
  omega

theorem Payload.table (hp : Payload u p) : Window 0x222ae0 0x206800 p := by
  have := inodeAddr_bounds u.isLt
  have slot := hp.slot
  unfold Window at slot ⊢
  omega

theorem Payload.link (hi : i < 256) (hp : Payload u p) : Link i p := by
  refine .inr ⟨hp.table,?_⟩
  by_cases eq : i = u.val
  · rw [eq,inodeAddr_toNat u.isLt]
    unfold Payload Window at hp
    unfold Window
    omega
  have apart := inodeAddr_apart hi u.isLt eq
  have slot := hp.slot
  unfold Window at slot ⊢
  omega

theorem Payload.detach (hi : i < 256) (hp : Payload u p) : Detach i p := by
  refine .inr ⟨hp.table,?_⟩
  by_cases eq : i = u.val
  · rw [eq,inodeAddr_toNat u.isLt]
    unfold Payload Window at hp
    unfold Window
    omega
  have apart := inodeAddr_apart hi u.isLt eq
  have slot := hp.slot
  unfold Window at slot ⊢
  omega

theorem readScope : Scope PutJournal.kept :=
  ⟨PutJournal.kept.input,fun _ hp => .inl (.inl hp)⟩

theorem linkScope (i : Nat) : Scope (Link i) :=
  ⟨fun p hp => PutJournal.kept.input p (hp.imp_right And.left),fun _ hp => .inl (.inl hp)⟩

theorem releaseScope (m : Ram) (i : Nat) : Scope (Release m i) :=
  ⟨fun p hp => PutJournal.kept.input p (hp.1.imp_right And.left),
    fun _ hp => ⟨.inl (.inl hp),.inl (.inl (.inl (.inl hp)))⟩⟩

theorem editScope (i : Nat) : Scope (PutJournal.edited i) :=
  ⟨PutJournal.edited.input,fun _ hp => .inl (.inl hp)⟩

theorem full (m : Ram) : Covers PutJournal.kept m :=
  fun _ _ _ hp => .inr hp.table

theorem linked (hi : i < 256) (m : Ram) : Covers (Link i) m :=
  fun _ _ _ hp => hp.link hi

theorem released (hi : i < 256) (clear : inoSize m i = 0) : Covers (PutJournal.edited i) m := by
  intro u pos p hp
  have ne : i ≠ u.val := by
    intro eq
    rw [ProcessFiles.size_read,← eq,clear] at pos
    exact (by decide : ¬ 0 < (0#64).toNat) pos
  have apart := inodeAddr_apart hi u.isLt ne
  have slot := hp.slot
  exact .inr ⟨hp.table,.inl (by unfold Window at slot ⊢; omega)⟩

theorem afterPut (hi : i < 256) (m : Ram) :
    Covers (Release m i) (output (putRam m i) 0x123fef8 0x123ff10 i) := by
  intro u pos p hp
  rw [ProcessFiles.size_read] at pos
  have nz : inoSize (output (putRam m i) 0x123fef8 0x123ff10 i) u.val ≠ 0 := by
    intro zero
    rw [zero] at pos
    exact (by decide : ¬ 0 < (0#64).toNat) pos
  exact ⟨hp.detach hi,PutKeptIntact.surviving hi u.isLt
    (s := 0x123fef8) (bp := 0x123ff10) ⟨by decide,by decide⟩ (.inr (.inr nz)) p hp.slot⟩

theorem forLink (i : Nat) (h : PutJournal.Cert n x Q) : LinkCert i n x Q :=
  h.mono fun _ hp => hp.imp_right And.left

theorem forPut (m : Ram) (h : LinkCert i n x Q) : ReleaseCert m i n x Q :=
  h.mono fun _ hp => by
    rcases hp.1 with old | ⟨table,miss⟩
    · exact .inl old
    exact .inr ⟨table,by unfold Window at miss ⊢; omega⟩

theorem forEdit (h : LinkCert i n x Q) : PutJournal.EditCert i n x Q := by
  apply h.mono
  rintro p (old | ⟨table,off | parent⟩)
  · exact .inl old
  · exact .inr ⟨table,by unfold Window at off ⊢; omega⟩
  · exact .inr ⟨table,by unfold Window at parent ⊢; omega⟩

theorem linkStore (hi : i < 256) :
    Avoids (Link i) (Write.store (inodeAddr i + 28) 0#32).journal := by
  have prev := SlotModel.FsRun.Paths.inodeWrite (off := 28) (v := 0#32) hi (by decide)
  have b := inodeAddr_bounds hi
  have off : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have other : Avoids (fun p => ¬ Window ((inodeAddr i).toNat + 28) 4 p)
      (Write.store (inodeAddr i + 28) 0#32).journal := by
    refine .store prev.1 ?_ (by omega)
    intro p hp missed
    exact missed (by unfold Window at hp ⊢; omega)
  refine ⟨prev.1,?_⟩
  rintro p y mem (old | ⟨_,missed⟩)
  · exact prev.2 p y mem old
  · exact other.2 p y mem missed

theorem detachStore (hi : i < 256) :
    Avoids (Detach i) (Write.store (inodeAddr i + 24) 0#64).journal := by
  have prev := SlotModel.FsRun.Paths.inodeWrite (off := 24) (v := 0#64) hi (by decide)
  have b := inodeAddr_bounds hi
  have off : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have other : Avoids (fun p => ¬ Window ((inodeAddr i).toNat + 24) 8 p)
      (Write.store (inodeAddr i + 24) 0#64).journal := by
    refine .store prev.1 ?_ (by omega)
    intro p hp missed
    exact missed (by unfold Window at hp ⊢; omega)
  refine ⟨prev.1,?_⟩
  rintro p y mem (old | ⟨_,missed⟩)
  · exact prev.2 p y mem old
  · exact other.2 p y mem missed

end Kernel.Proofs.Direct.ProcessOutside.Remove
