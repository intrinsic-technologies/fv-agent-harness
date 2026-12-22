import Kernel.Proofs.ProcessFilesBulk

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Direct.CopyGuard
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld}

theorem UserCopy.Bulk.fileCallerOut (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m true i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable (fun _ => False) true i
          (Direct.UserCopy.Bulk.user (!true) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal true x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ HighCert.ServicePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 → HighCert.OffKey w q len.toNat) →
      RxOutAt x.regs[2] →
      HighCert.FileTrack (CopyGuard.Entry i) w C K D J (n+1) x (Direct.UserCopy.Bulk.Result true i va q len s ret x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.fileOut (P := CopyGuard.Entry i) hw m i va len
  refine ⟨n,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ out
  refine run h ?_ log slot offK kfree klow keepK keyQ out (CopyGuard.Entry.out h b)
  intro ne ok
  have buf := b ne ok
  exact ⟨buf.tree,buf.backed,buf.kernel,fun j hj dma => (buf.stable j hj dma).elim,
    buf.spill,buf.apart,buf.fixed⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

tames_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.consume_ringTameP
copyu_read SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.consume_ringTameP

copy_replay Kernel.Proofs.FileReplay [
  Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.callerOutS => Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.fileCallerOut,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markTrack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markTrack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markStack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.rec => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.rec,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.bind => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.bind,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.issue => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.issue,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.done => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.done,
  Kernel.Proofs.Direct.SlotModel.StackCopy.awayEntries => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.awayEntries,
  Kernel.Proofs.Direct.SlotModel.StackCopy.CopySite => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.CopySite,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issue => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issue,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.done => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.rec => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.rec,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.original => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.original,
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
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.consume_ringTameP
  Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.sys_readTameC
