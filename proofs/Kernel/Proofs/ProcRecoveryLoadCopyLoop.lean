import Kernel.Proofs.ProcRecoveryLoadCopyRound

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def copyCharge (va len filesz : Addr) : Nat → Addr → Nat
  | 0, _ => 3
  | k+1, done =>
    if done.toNat < len.toNat then
      fragmentCost va len filesz done +
        copyCharge va len filesz k (done + copyCount va len filesz done)
    else 3

structure CopyExit (i : Fin 16) (s len : Addr) (y z : View) : Prop extends Cursor i s len z where
  pc : z.pc = 0x2064c3
  change : Transfer i s y.ram z.ram

variable {i : Fin 16} {s src info done len count : Addr} {x y z u : View}
  {w : InitialWorld} {D : Addr → Prop} {j : Nat} {m : Ram} {r : RoleLoader.Role}

theorem copyDone (h : Caller i s src info x) (a : CopyHead i s done y)
    (eq : done = len) (read : memLoad y.ram (s-112) 64 = len)
    (back : UserRun.SlotBacked y.ram i) : Cert 3 y (CopyExit i s len y) := by
  subst done
  refine (copyTest h a read).weaken fun z post => ?_
  refine ⟨post.toCursor,by rw [post.pc,ite_eq_left (Nat.le_refl _)],?_⟩
  rw [post.mem]
  exact ⟨Frame.refl _,back⟩

theorem Progress.follow (a : Progress i s count y z) (rest : CopyExit i s len z u) :
    CopyExit i s len y u := ⟨rest.toCursor,rest.pc,a.change.trans rest.change⟩

theorem copyLoop (hw : valid w) (h : Caller i s src info x)
    (a : CopyHead i s done y) (p : Prepared w r i s src j m y.ram)
    (bound : done.toNat ≤ (phMemsz m (phAt j)).toNat) (k : Nat)
    (rem : (phMemsz m (phAt j)).toNat-done.toNat ≤ k) :
    HighCert.PublicTrack w D (journal i)
      (copyCharge (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j)) k done)
      y (CopyExit i s (phMemsz m (phAt j)) y) := by
  induction k generalizing done y with
  | zero =>
    rw [copyCharge]
    exact .ofDirect (copyDone h a (BitVec.eq_of_toNat_eq (by omega)) p.fields.len p.space.backed)
  | succ k ih =>
    rw [copyCharge]
    split
    · rename_i more
      refine (copyRound hw h a p more).bind fun z res => ?_
      have c := copy_step p.valid more
      have left := Nat.lt_of_lt_of_le c.decreases rem
      exact (ih res.toCopyHead (p.after h res.change) c.fits (Nat.le_of_lt_succ left)).weaken
        fun _ result => res.follow result
    · exact .ofDirect (copyDone h a (BitVec.eq_of_toNat_eq (by omega)) p.fields.len p.space.backed)

def segmentCopyCost (m : Ram) (j : Nat) :=
  copyCharge (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j))
    (phMemsz m (phAt j)).toNat 0

theorem copySegment (hw : valid w) (h : Caller i s src info x)
    (a : CopyHead i s 0 y) (p : Prepared w r i s src j m y.ram) :
    HighCert.PublicTrack w D (journal i) (segmentCopyCost m j)
      y (CopyExit i s (phMemsz m (phAt j)) y) :=
  copyLoop hw h a p (Nat.zero_le _) _ (Nat.sub_le _ _)

end Kernel.Proofs.Direct.ProcRecovery.Load
