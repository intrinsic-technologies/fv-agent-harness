import Kernel.Proofs.ProcessLaunchCopyRound

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Elf (baByte)
open Kernel.Proofs.KernelObjects.ElfLoader UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def SegmentBytes (w : InitialWorld) (r : RoleLoader.Role) (m : Ram) (j : Nat) (i : Fin 16)
    (before after : Ram) (done : Nat) : Prop :=
  ∀ v : Addr, 0x100000000 ≤ v.toNat → v.toNat < 0x102000000 →
    peek after (physical i v) =
      if (phVa m (phAt j)).toNat ≤ v.toNat ∧ v.toNat < (phVa m (phAt j)).toNat + done then
        some (if v.toNat - (phVa m (phAt j)).toNat < (phFilesz m (phAt j)).toNat
          then baByte (r.bytes w) ((phOff m (phAt j)).toNat + (v.toNat - (phVa m (phAt j)).toNat))
          else 0)
      else peek before (physical i v)

variable {i : Fin 16} {s src info done len : Addr} {x y z u : View}
  {w : InitialWorld} {D : Addr → Prop} {j : Nat} {m t : Ram} {r : RoleLoader.Role}

theorem SegmentBytes.start (w : InitialWorld) (r : RoleLoader.Role) (m : Ram) (j : Nat)
    (i : Fin 16) (t : Ram) : SegmentBytes w r m j i t t 0 := by
  intro v _ _
  rw [ite_eq_right (by omega)]

theorem SegmentBytes.round {b t q : Ram} {size count : Addr} {c : CopyStep (phVa m (phAt j)) (phMemsz m (phAt j))
      (phOff m (phAt j)) (phFilesz m (phAt j)) size done count}
    (h : SegmentBytes w r m j i b t done.toNat)
    (step : RoundBytes i (r.bytes w) (phVa m (phAt j)) (phOff m (phAt j)) (phFilesz m (phAt j))
      done count t q) :
    SegmentBytes w r m j i b q (done+count).toNat := by
  intro v lo hi
  have cur := c.current
  have next := c.next
  rw [next]
  by_cases win : (done + phVa m (phAt j)).toNat ≤ v.toNat ∧
      v.toNat < (done + phVa m (phAt j)).toNat + count.toNat
  · have now : (phVa m (phAt j)).toNat ≤ v.toNat ∧
        v.toNat < (phVa m (phAt j)).toNat + (done.toNat + count.toNat) := ⟨by omega,by omega⟩
    rw [step.written v ⟨lo,by omega⟩ win.1 win.2,ite_eq_left now]
  · rw [step.others v lo hi win,h v lo hi]
    by_cases old : (phVa m (phAt j)).toNat ≤ v.toNat ∧ v.toNat < (phVa m (phAt j)).toNat + done.toNat
    · have now : (phVa m (phAt j)).toNat ≤ v.toNat ∧
          v.toNat < (phVa m (phAt j)).toNat + (done.toNat + count.toNat) := ⟨old.1,by omega⟩
      rw [ite_eq_left old,ite_eq_left now]
    · have now : ¬ ((phVa m (phAt j)).toNat ≤ v.toNat ∧
          v.toNat < (phVa m (phAt j)).toNat + (done.toNat + count.toNat)) := by omega
      rw [ite_eq_right old,ite_eq_right now]

theorem copyDoneExact (h : Caller i s src info x) (a : CopyHead i s done y)
    (eq : done = len) (read : memLoad y.ram (s-112) 64 = len)
    (back : UserRun.SlotBacked y.ram i) :
    Cert 3 y (fun z => CopyExit i s len y z ∧ z.ram = y.ram) := by
  subst done
  refine (copyTest h a read).weaken fun z post => ?_
  refine ⟨⟨post.toCursor,by rw [post.pc,ite_eq_left (Nat.le_refl _)],?_⟩,post.mem⟩
  rw [post.mem]
  exact ⟨Frame.refl _,back⟩

theorem copyLoopExact (hw : valid w) (h : Caller i s src info x) (y0 : View)
    (a : CopyHead i s done y) (p : Prepared w r i s src j m y.ram)
    (inv : SegmentBytes w r m j i y0.ram y.ram done.toNat)
    (bound : done.toNat ≤ (phMemsz m (phAt j)).toNat) (k : Nat)
    (rem : (phMemsz m (phAt j)).toNat-done.toNat ≤ k) :
    HighCert.PublicTrack w D (journal i)
      (copyCharge (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j)) k done)
      y (fun z => CopyExit i s (phMemsz m (phAt j)) y z ∧
        SegmentBytes w r m j i y0.ram z.ram (phMemsz m (phAt j)).toNat) := by
  induction k generalizing done y with
  | zero =>
    rw [copyCharge]
    have eq : done = phMemsz m (phAt j) := BitVec.eq_of_toNat_eq (by omega)
    refine .ofDirect ((copyDoneExact h a eq p.fields.len p.space.backed).weaken fun z res => ?_)
    refine ⟨res.1,?_⟩
    rw [res.2,← eq]
    exact inv
  | succ k ih =>
    rw [copyCharge]
    split
    · rename_i more
      refine (copyRoundExact hw h a p more).bind fun z res => ?_
      have c := copy_step p.valid more
      have left := Nat.lt_of_lt_of_le c.decreases rem
      have inv' := SegmentBytes.round (c := c) inv res.2
      exact (ih res.1.toCopyHead (p.after h res.1.change) inv' c.fits
        (Nat.le_of_lt_succ left)).weaken fun _ result => ⟨res.1.follow result.1,result.2⟩
    · have eq : done = phMemsz m (phAt j) := BitVec.eq_of_toNat_eq (by omega)
      refine .ofDirect ((copyDoneExact h a eq p.fields.len p.space.backed).weaken fun z res => ?_)
      refine ⟨res.1,?_⟩
      rw [res.2,← eq]
      exact inv

theorem copySegmentExact (hw : valid w) (h : Caller i s src info x)
    (a : CopyHead i s 0 y) (p : Prepared w r i s src j m y.ram) :
    HighCert.PublicTrack w D (journal i) (segmentCopyCost m j) y (fun z =>
      CopyExit i s (phMemsz m (phAt j)) y z ∧
        SegmentBytes w r m j i y.ram z.ram (phMemsz m (phAt j)).toNat) :=
  copyLoopExact hw h y a p (SegmentBytes.start w r m j i y.ram) (Nat.zero_le _) _ (Nat.sub_le _ _)

end Kernel.Proofs.Direct.ProcRecovery.Load
