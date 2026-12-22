import Kernel.Proofs.ProcessFilePoolHeaders
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessFilePool.Resolve
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Kept (U : Fin 4 → Prop) := IncludeHeaders (Reap.ReleaseP U)
abbrev AllKept := IncludeHeaders Reap.ReleaseAll

theorem allOf {U : Fin 4 → Prop} {p : Addr} (hp : Kept U p) : AllKept p :=
  hp.imp_left Reap.ReleaseAll.of

theorem ofJournal {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : Registry.PC.ReapJournal.Cert n x Q) : Registry.PC.Avoid.OtherCert (Kept U) n x Q := by
  apply h.mono
  rintro p (old | header)
  · exact old.elim (fun f => .inl (ReleaseP.kept f)) Or.inr
  exact .inl (.inr (Headers.files header))

theorem avoidPipe {p n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 12) :
    Avoids AllKept (Write.store (pipeField p off) v).journal := by
  have := pipeField_toNat (i := p) (off := off) (by omega)
  apply IncludeHeaders.store (Reap.avoid_pipeField hp lo hi) (by omega)
  rintro q hit (slot | file)
  · unfold Window at hit
    unfold Slots Window at slot
    omega
  unfold Window at hit
  omega

theorem avoidRow {p : Nat} {U : Fin 4 → Prop} {n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 20) (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Avoids (Kept U) (Write.store (pipeField p off) v).journal := by
  have := pipeField_toNat (i := p) (off := off) (by omega)
  apply IncludeHeaders.store (Reap.avoid_pipeRow hp lo hi out) (by omega)
  rintro q hit (slot | file)
  · unfold Window at hit
    unfold Slots Window at slot
    omega
  unfold Window at hit
  omega

theorem avoidUsed {p : Nat} {U : Fin 4 → Prop} {v : BitVec 32} (hp : p < 16)
    (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Avoids (Kept U) (Write.store (pipeField p 0) v).journal := by
  have := pipeField_toNat (i := p) (off := 0) (by omega)
  apply IncludeHeaders.store (Reap.avoid_used hp out) (by omega)
  rintro q hit (slot | file)
  · unfold Window at hit
    unfold Slots Window at slot
    omega
  unfold Window at hit
  omega

copy_replay Kernel.Proofs.PoolResolve [
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.ReleaseP =>
    Kernel.Proofs.Direct.ProcessFilePool.Resolve.Kept,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.ReleaseAll =>
    Kernel.Proofs.Direct.ProcessFilePool.Resolve.AllKept,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.ReleaseAll.of =>
    Kernel.Proofs.Direct.ProcessFilePool.Resolve.allOf,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.ReleaseP.ofJournal =>
    Kernel.Proofs.Direct.ProcessFilePool.Resolve.ofJournal,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_pipeField =>
    Kernel.Proofs.Direct.ProcessFilePool.Resolve.avoidPipe,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_pipeRow =>
    Kernel.Proofs.Direct.ProcessFilePool.Resolve.avoidRow,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.avoid_used =>
    Kernel.Proofs.Direct.ProcessFilePool.Resolve.avoidUsed
] in Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap.resolveAvoid

end Kernel.Proofs.Direct.ProcessFilePool.Resolve
