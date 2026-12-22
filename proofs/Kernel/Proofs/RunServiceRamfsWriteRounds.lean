import Kernel.Proofs.RunServiceRamfsWriteCopy

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {s off len : Addr} {i k j n : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

inductive Rounds (i : Nat) (off len : Addr) : Ram → Nat → Ram → Nat → Nat → Prop
  | complete {m : Ram} {k : Nat} (done : k = len.toNat) : Rounds i off len m k m k 3
  | short {m : Ram} {k : Nat} (more : k < len.toNat) (hole : blockWord m i off k = 0)
      (full : AllFull m) : Rounds i off len m k m k (16+(8+(16*poolWords+15)))
  | step {m : Ram} {k : Nat} {t : Ram} {cost : Nat} {r : Ram} {j n : Nat} (more : k < len.toNat) (pick : GetBlock i off k m t cost)
      (rest : Rounds i off len t (k+chunkLen off len k) r j n) :
      Rounds i off len m k r j (16+(cost+(copyCost (chunkLen off len k)+n)))

theorem rounds (i : Nat) (off len : Addr) (m : Ram) (k : Nat) (fit : k ≤ len.toNat) :
    ∃ r j n, j ≤ len.toNat ∧ Rounds i off len m k r j n := by
  suffices ∀ fuel : Nat, len.toNat-k ≤ fuel →
      ∃ r j n, j ≤ len.toNat ∧ Rounds i off len m k r j n from this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing m k with
  | zero =>
    intro bound
    exact ⟨_,_,_,fit,.complete (by omega)⟩
  | succ fuel ih =>
    intro bound
    by_cases more : k < len.toNat
    · rcases getBlock m i off k with ⟨hole,full⟩ | ⟨t,cost,pick⟩
      · exact ⟨_,_,_,fit,.short more hole full⟩
      have bounds := chunkBounds off more
      obtain ⟨r,j,n,le,rest⟩ := ih t (k+chunkLen off len k) bounds.2.2 (by omega)
      exact ⟨r,j,_,le,.step more pick rest⟩
    · exact ⟨_,_,_,fit,.complete (by omega)⟩

theorem endLoop (safe : Away w K) (loop : Loop x s i k y)
    (cur : Current w x s i m y.ram) (done : k = x.regs[1].toNat) :
    Track w C K 3 y (Ended w x s i k m) := by
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.loop_test
    loop (Nat.le_of_eq done))).weaken ?_
  rintro z ⟨test,mem⟩
  exact ⟨by rw [mem]; exact cur,test.toLoopRegs,
    test.pc.trans (ite_eq_left (Nat.le_of_eq done.symm)),by rw [mem]; exact loop.locals⟩

theorem nextChunk (safe : Away w K) (a : Writer x s i) (more : k < x.regs[1].toNat)
    (loop : Loop x s i k y) (cur : Current w x s i m y.ram) :
    Track w C K 16 y (fun z =>
      Current w x s i m z.ram ∧ ColdGuardWrite.Checked x s i k z.ram z) := by
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.chunk
    loop a.stack a.hi a.room more)).weaken fun z h => ?_
  rw [h.ram]
  exact ⟨cur,h⟩

theorem Rounds.track (path : Rounds i x.regs[6] x.regs[1] m k r j n)
    (hw : valid w) (safe : Away w K) (a : Writer x s i)
    (loop : Loop x s i k y) (cur : Current w x s i m y.ram) :
    Track w C K n y (Ended w x s i j r) := by
  induction path generalizing y with
  | complete done => exact endLoop safe loop cur done
  | short more hole full =>
    refine (nextChunk safe a more loop cur).bind ?_
    rintro t ⟨now,h⟩
    exact endFull safe a more now h hole full
  | step more pick _ ih =>
    refine (nextChunk safe a more loop cur).bind ?_
    rintro t ⟨now,h⟩
    refine (pick.track hw safe a more now h).bind fun v ready => ?_
    refine (copyChunk hw safe a more ready).bind ?_
    rintro z ⟨again,post⟩
    exact ih again post

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
