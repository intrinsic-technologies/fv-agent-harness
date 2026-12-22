import Kernel.Proofs.ProcessFilesBulk
import Kernel.Proofs.UserCopyFsStat

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.ListReplay [
  Kernel.Proofs.Direct.SlotModel.StackCopy.markTrack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markTrack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markStack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.bind => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.bind,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.issue => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.issue,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.done => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.done,
  Kernel.Proofs.Direct.SlotModel.StackCopy.awayEntries => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.awayEntries,
  Kernel.Proofs.Direct.SlotModel.StackCopy.CopySite => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.CopySite,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issue => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issue,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.done => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.bind => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.weaken => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memory => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memory,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOp => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOp,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOpX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOpX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issueX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issueX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.iterate => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.iterate,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.ofStack => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.ofStack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.self => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.self,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.atPc => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.atPc,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.keep => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.keep,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.journal_outside => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.journal_outside
] in
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsFill.trackS

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {c : PlatformState}
    {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {j : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsCopy.trackBefore [Kernel.Proofs.NetworkConfig] (a : DentsCopy rs m n j (view c)) (bound : j ≤ 56)
    (caller : rs[7] = Transport.proc KernelLinkMap.pinned i) (ctx : CopyContext w e i c) :
    ∃ cost, HighCert.FileTrack (fun _ => True) w (i ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (cost+1) (view c) (DentsResult i rs[2] j (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨cost,run⟩ :=
    StackCopy.UserCopy.Bulk.fileOut (P := fun _ => True) hw (view c).ram i rs[2]
      (BitVec.ofNat 64 (72*j))
  refine ⟨cost,?_⟩
  have low := dentsLow bound ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x629980 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  have outside : StackCopy.RxOutAt (view c).regs[2] := by
    rw [a.src]
    unfold StackCopy.RxOutAt
    decide
  apply HighCert.FileTrack.journal_outside
  refine run (a.request caller ctx.resident.layout) ?_ ?_ id ?_
    SysTransition.phys_kstack (fun _ hp => hp.lt32) ?_ (fun _ _ => low.offKey hw) outside trivial
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩
  · intro _ t ht hit
    have hi := (dentsByte bound t ht).2
    have lo := (UserState.slot_high hit).1
    omega
  · intro t ht
    obtain ⟨lo,hi⟩ := dentsByte bound t ht
    exact SysTransition.PhysKeep.not_buffer lo hi

omit [Kernel.Proofs.NetworkConfig] in
theorem DentsFill.trackBefore {j i : Nat} {x : View} {r : Ram}
    (a : DentsFill j i r x) (room : j < 56) (w : InitialWorld) (slot : Fin 16) :
    HighCert.FileTrack (fun _ => True) w (slot ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true slot) (Direct.Fill.cost 72) x
      (Direct.Fill.Post 0x123feb0 0x204518 (dentsAddr j) 72 x) :=
  Kernel.Proofs.ListReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsFill.trackS
    (P := fun _ => True) a room w slot

abbrev ListTrack := HighCert.FileTrack (fun _ => True)
abbrev ListTrack.follow := @HighCert.FileTrack.follow inferInstance (fun _ => True)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
