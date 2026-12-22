import Kernel.Proofs.ProcessFilesCopies
import Kernel.Proofs.UserCopyCallerRead

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.FileReplay [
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
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutX
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInRestP

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {P : View → Prop} {w : InitialWorld}

theorem UserCopy.Bulk.fileOut (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m true i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D true i
          (Direct.UserCopy.Bulk.user (!true) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal true x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ HighCert.ServicePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m true i va len = 0 → HighCert.OffKey w q len.toNat) →
      RxOutAt x.regs[2] → P x →
      HighCert.FileTrack P w C K D J (n+1) x (Direct.UserCopy.Bulk.Result true i va q len s ret x) := by
  obtain ⟨n,run⟩ := Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutX (P := P) hw m i va len
  refine ⟨n,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ out _
  have lo := h.lo
  have hi := h.hi
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  refine Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.headUS (UserCopy.pushK (Direct.UserCopy.saveSites (Direct.UserCopy.Bulk.kind true))
    (entry_skip _) h.pc sp h.upper (by omega) (by omega)) kfree (.inr out)
      (by unfold Files.CopySite; rw [h.pc]; decide) ?_
  rintro y ⟨sample,rfl⟩
  exact (run h b log slot offK kfree klow keepK keyQ sample)

theorem UserCopy.Bulk.fileIn (hw : valid w) (m : Ram) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m false i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D false i
          (Direct.UserCopy.Bulk.user (!false) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal false x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ HighCert.ServicePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m false i va len = 0 → HighCert.OffKey w q len.toNat) →
      P x →
      HighCert.FileTrack P w C K D J n x (Direct.UserCopy.Bulk.Result false i va q len s ret x) := by
  obtain ⟨n,run⟩ := Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyInRestP (P := P) hw m i va len
  refine ⟨n+1,?_⟩
  intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ _
  have lo := h.lo
  have hi := h.hi
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  refine Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.headUS (UserCopy.pushK (Direct.UserCopy.saveSites (Direct.UserCopy.Bulk.kind false))
    (entry_skip _) h.pc sp h.upper (by omega) (by omega)) kfree (.inl (by rw [h.pc]; decide))
      (by unfold Files.CopySite; rw [h.pc]; decide) ?_
  rintro y ⟨sample,rfl⟩
  exact (run h b log slot offK kfree klow keepK keyQ sample)

end Kernel.Proofs.Direct.SlotModel.StackCopy
