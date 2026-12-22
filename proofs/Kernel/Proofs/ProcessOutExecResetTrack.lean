import Kernel.Proofs.ProcessOutExecBuffers
import Kernel.Proofs.UserCopyExecRestore

set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.ProcessOutExecTrack [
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
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.HighCopy.memcpy_tameP

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Direct.RoleLoader (proc proc_nat tf tf_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {i : Fin 16} {x : View} {w : InitialWorld} {entry : Addr}

theorem execKeepContext {p : Addr} (lo : (proc i).toNat ≤ p.toNat)
    (hi : p.toNat < (proc i).toNat + 688) : ¬ HighCert.execKeep p := by
  rintro (old | hMetadata)
  · exact execContextFree (i := i) lo hi old
  have := proc_nat i
  unfold Direct.FsRun.Metadata Window at hMetadata
  omega

theorem ExecResetCall.trackMeta (h : ExecResetCall i entry x) :
    HighCert.FileTrack (fun _ => True) w (i ≠ 0) HighCert.execKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (Direct.Fill.cost 176) x
      (Direct.Fill.Post 0x123fe40 0x2017ca (tf i) 176 x) := by
  have base := proc_nat i
  have pos := tf_nat i
  have save : ∀ j, j < 8 → ¬ HighCert.execKeep (x.regs[4] - 8#64 + BitVec.ofNat 64 j) := by
    intro j hj hit
    rw [h.sp] at hit
    change HighCert.execKeep (0x123fe40 + BitVec.ofNat 64 j) at hit
    have low := HighCert.execKeep_tight hit
    rw [addr_sum _ _ (by simp; omega)] at low
    simp only [BitVec.reduceToNat] at low
    omega
  have dest : ∀ j, j < 176 → ¬ HighCert.execKeep (tf i + bump j) := by
    intro j hj
    have ea : (tf i + bump j).toNat = (tf i).toNat + j := addr_sum _ j (by omega)
    exact execKeepContext (i := i) (by omega) (by omega)
  exact (Kernel.Proofs.ProcessOutExecTrack.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.Fill.run_keepTameP
    (P := fun _ => True) (w := w) (C := i ≠ 0) (D := fun _ => False) (J := UserCopy.Bulk.slotStores true i)
    h.caller (by decide) (by decide) (fun _ => by omega) (fun _ => by omega) save dest).weaken
    fun _ post => post.1

variable [Kernel.Proofs.NetworkConfig]

theorem execFxTrackMeta (args : ExecFxArgs i x) (hw : valid w) (code : Immutable x.ram)
    (pres : Present x.ram) :
    HighCert.FileTrack (fun _ => True) w (i ≠ 0) HighCert.execKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (Direct.HighCopy.cost 512) x (ExecFxResult i x) := by
  have call := execFxCaller args code pres
  have base := proc_nat i
  have dest : Inside SlotModel.Workspace (proc i) 512 :=
    ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩
  have pos (k : Nat) (hk : k < 512) : (proc i + bump k).toNat = (proc i).toNat + k :=
    addr_sum _ k (by omega)
  have source (k : Nat) (hk : k < 512) : (0x20c040 + bump k).toNat < 0x20c578 :=
    (execFxRom.byte k hk).2
  refine HighCert.FileTrack.journal_outside
    (Kernel.Proofs.ProcessOutExecTrack.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.HighCopy.memcpy_tameP (P := fun _ => True) call
      ?_ (Direct.HighCopy.input_stable (dest.mono fun _ h => SlotModel.Workspace.input h))
      (fun k hk _ _ => .inl (dest.byte k hk)) ?_ ?_ ?_ ?_
      (Direct.HighCert.OffKey.low hw (by decide)) (Direct.HighCert.OffKey.low hw (by omega))
      (by decide) (by decide))
  · intro k hk dma
    have := source k hk
    unfold Direct.HighCert.Dma at dma
    omega
  · intro _ k hk
    have := source k hk
    exact execLowService (by omega)
  · intro _ k hk
    have := pos k hk
    exact execLowService (by omega)
  · intro k hk
    have := pos k hk
    exact execKeepContext (i := i) (by omega) (by omega)
  · exact fun _ hp stack => (HighCert.execKeep_fit i).stack _ hp stack

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
