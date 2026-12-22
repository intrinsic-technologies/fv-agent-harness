import Kernel.Proofs.ProcessSwitchServiceNetJournal

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep TimeKeep)
open Kernel.Proofs.Direct.RandomRun (capped permission AtCopy Answer)
open Kernel.Proofs.Direct.SlotModel.RandomRun (UserWrite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {J : Addr → UInt8 → Prop}
  {m : Ram} {i : Fin 16} {va raw : Addr}

theorem randomJournalTrack (hw : valid w) (ok : permission m i va raw = 0)
    : ∃ n, ∀ {x : View}, Direct.RandomRun.Args m i va raw x → Direct.Present x.ram →
      UserState.Tree x.ram i → UserRun.SlotBacked x.ram i →
      (∀ d, d < capped raw → ∀ q v, Kernel.Spec.PageTable.userByteAddress x.ram i
        (va.toNat+d) true q → J q v) →
      ATrackC w (i ≠ 0) PhysKeep (fun _ => False) J n x (Answer i x) := by
  obtain ⟨n1,acc⟩ :=
    StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.accessGranted
      (w := w) (C := i ≠ 0) (D := fun _ => False) (J := J) ok
  obtain ⟨n2,copy⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw m i va (bump (capped raw))
  refine ⟨n1 + ((n2+1) + 11),?_⟩
  intro x args present tree backed record
  refine ((ATrackX.withPresent (acc args) present).toC).bind ?_
  rintro y ⟨a,p⟩
  have src := RandomRun.source i a p
  have req := RandomRun.AtCopy.request args a
  obtain ⟨_,_,tree',backed'⟩ := a.resources args.proc args.layout tree backed
  have len : capped x.regs[2] = capped raw := by rw [args.len]
  have kern : Direct.UserCopy.Bulk.user (!true) y = 0x629980 := a.src
  have bound := Direct.RandomRun.capped_bound raw
  refine (copy (C := i ≠ 0) (K := PhysKeep) (D := fun _ => False) (J := J)
    (q := 0x629980) req ?_ ?_ id ?_ (fun p hp => StackCopy.PhysKeep.awayStack p hp)
    (fun _ hp => stackPhysKeep_low hp) ?_ ?_ ?_).bind ?_
  · intro _ _
    rw [kern]
    have read := src.read
    rw [a.src,len] at read
    have stack := src.stack
    have slot := src.slot
    rw [len] at stack slot
    refine ⟨tree',backed',?_,RandomRun.bufferStable raw,?_,?_,fun h => by contradiction⟩
    · rw [RandomRun.countNat]; exact read
    · rw [RandomRun.countNat]; exact stack
    · rw [RandomRun.countNat]; exact slot
  · intro _ _ q v log
    obtain ⟨d,hd,hit,_⟩ := log
    rw [RandomRun.countNat] at hd
    apply record d hd q v
    have pages : Frame (c6iMetalLayout.slotTables i).contains x.ram y.ram := by
      refine a.frame.mono ?_
      intro p hp
      have area := (UserState.PageReads.slot hp).1
      have small := Direct.RandomRun.capped_bound x.regs[2]
      unfold BootPT.area at area
      unfold Direct.RandomRun.protectedByCall Rng.OutsideState Direct.RandomRun.outsideBuffer Window
      omega
    have walk : Kernel.Spec.PageTable.walkUserVa y.ram (c6iMetalLayout.slotPml4 i) (va.toNat+d) =
        Kernel.Spec.PageTable.walkUserVa x.ram (c6iMetalLayout.slotPml4 i) (va.toNat+d) :=
      tree.holds.walk_frame pages _ _ _ _
    unfold Kernel.Spec.PageTable.userByteAddress at hit
    rw [walk] at hit
    exact hit
  · intro _ k hk
    apply SysTransition.low_private
    rw [RandomRun.countNat] at hk
    unfold bump
    bv_omega
  · intro k hk
    rw [RandomRun.countNat] at hk
    exact stackPhysKeep_buffer (by omega)
  · intro _ _
    rw [RandomRun.countNat]
    exact Direct.HighCert.OffKey.low hw (by rw [show (6461824 : Addr).toNat = 6461824 from rfl]; omega)
  · rw [a.src]
    exact SysTransition.rxOut_low (by decide)
  intro z r
  exact (StackCopy.PhysX.Kernel.Proofs.Direct.SlotModel.StackCopy.PhysTrack.RandomRun.fromCopy
    (w := w) (C := i ≠ 0) (D := fun _ => False) (J := J) a r.pc
    (r.sp.trans (by decide)) r.bx r.frame).toC

tames_read SlotModel.HighCert.randomJournalTrack

end Kernel.Proofs.Direct.SlotModel.HighCert
