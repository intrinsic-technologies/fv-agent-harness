import Kernel.Proofs.RunGuardPhysicalReleaseJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe.Linked Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ReleaseP (U : Fin 4 → Prop) := Widen (Close.ReleaseP U)
abbrev ReleaseAll := Widen Close.ReleaseAll

theorem ReleaseAll.of {U : Fin 4 → Prop} {p : Addr} (hp : ReleaseP U p) : ReleaseAll p :=
  hp.elim (fun h => .inl (Close.ReleaseAll.of h)) Or.inr

theorem ReleaseP.ofJournal {U : Fin 4 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : ReapJournal.Cert n x Q) : Avoid.OtherCert (ReleaseP U) n x Q :=
  h.mono fun _ hp => hp.elim (fun f => .inl (Close.ReleaseP.kept f)) Or.inr

theorem avoid_fdArea {a : Addr} {n : Nat} {v : BitVec n} (i : Fin 16)
    (lo : 0x20d210 + 912 * i.val + 776 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 0x20d210 + 912 * i.val + 904) :
    Avoids ReleaseAll (Write.store a v).journal := by
  apply widenStore (Close.avoid_fdArea i lo hi) (by omega)
  intro p hp hit
  unfold Window at hp
  rcases hit with (u | ⟨j,h⟩) | pid | (c | d) | budget | admin
  · unfold Window at u
    omega
  · unfold Window at h
    by_cases eq : i.val = j.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at c
    omega
  · unfold Window at d
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

theorem avoid_fileField {n : Nat} {v : BitVec n} (j : Fin 128) {off : Nat}
    (small : off < 24) (bound : off + n/8 ≤ 24) :
    Avoids ReleaseAll (Write.store (fileField j.val off) v).journal := by
  have := fileField_toNat (i := j.val) (off := off) (by omega)
  apply widenStore (Close.avoid_fileField j small bound) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

theorem avoid_pipeField {p n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 12) :
    Avoids ReleaseAll (Write.store (pipeField p off) v).journal := by
  have := pipeField_toNat (i := p) (off := off) (by omega)
  apply widenStore (Close.avoid_pipeField hp lo hi) (by omega)
  intro q hq hit
  have := hit.bounds
  unfold Window at hq
  omega

theorem avoid_pipeRow {p : Nat} {U : Fin 4 → Prop} {n : Nat} {v : BitVec n} (hp : p < 16) {off : Nat}
    (lo : 4 ≤ off) (hi : off + n/8 ≤ 20) (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Avoids (ReleaseP U) (Write.store (pipeField p off) v).journal := by
  have := pipeField_toNat (i := p) (off := off) (by omega)
  apply widenStore (Close.avoid_pipeRow hp lo hi out) (by omega)
  intro q hq hit
  have := hit.bounds
  unfold Window at hq
  omega

theorem avoid_used {p : Nat} {U : Fin 4 → Prop} {v : BitVec 32} (hp : p < 16)
    (out : ∀ q : Fin 4, q.val = p → ¬ U q) :
    Avoids (ReleaseP U) (Write.store (pipeField p 0) v).journal := by
  have := pipeField_toNat (i := p) (off := 0) (by omega)
  apply widenStore (Close.avoid_used hp out) (by omega)
  intro q hq hit
  have := hit.bounds
  unfold Window at hq
  omega

reap_release Kernel.Proofs.Direct.SlotModel.FsRecovery.Close for
  decrementAvoid
  dropRefAvoid
  clearKindAvoid
  epilogueAvoid

reap_release Kernel.Proofs.Direct.SlotModel.FsRecovery.Close for
  resetWordsAvoid
  freeWriterAvoid
  freeReaderAvoid
  writerCountAvoid
  readerCountAvoid
  putWriterAvoid
  putReaderAvoid

reap_release Kernel.Proofs.Direct.SlotModel.FsRecovery.Close for
  resolveReaderAvoid
  resolveWriterAvoid
  resolveAvoid
  lastReturnAvoid
  lastReleaseAvoid
  ofilePutAvoid

reap_release Kernel.Proofs.Direct.SlotModel.FsRecovery.Close for
  clearAllAvoid
  loopPutAvoid
  releaseCellAvoid
  cellAvoid
  nextCellAvoid
  sweepAvoid
  closeTableAvoid

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Reap

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Reap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

reap_release Kernel.Proofs.Direct.SlotModel.ProcessRun for
  AtClose.sweepAvoid exitHandlesAvoid exitReleaseAvoid

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Reap
