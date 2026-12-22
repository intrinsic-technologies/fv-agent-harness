import Kernel.Proofs.ServiceNoFileRetain
import Kernel.Proofs.ProcessChildrenRetain
import Kernel.Proofs.ProcessDescriptorsSurvive
import Kernel.Proofs.ProcessDescriptorsKeep
import Kernel.Proofs.ProcessDescriptorsPaths
import Kernel.Proofs.RunGuardAnswerChannels

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Retains UsedAt)

variable {a : KernelArtifact} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c d : PlatformState} {k l j m : Nat} {i : Fin 16}

theorem Fixed.answerSweep (history : Fixed a (traceWith e sig b) k)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (atX : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (inside : BlockFrame.Interior (traceWith e sig b) k m)
    (before : Span e sig RunGuardCold.AnswerChannels.Fixed k x l y)
    (sweep : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt c.cpu.external)) l y j c)
    (kept : Retains y.cpu.external c.cpu.external)
    (after : Span e sig RunGuardCold.AnswerChannels.Fixed j c m d)
    (rt : FsRun.RuntimeTables w d.cpu.external)
    (others : ∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
      ramReadU32 c.cpu.external (Transport.fdAddr link q f) =
        ramReadU32 y.cpu.external (Transport.fdAddr link q f))
    (dead : ¬ Transport.live link d i) :
    Fixed a (traceWith e sig b) m := by
  have path := RunGuardCold.AnswerChannels.join before sweep after
  obtain ⟨_,atD,steps⟩ := path.traced atX cov
  have le := SlotModel.FaultDispatch.RolesCut.span_le path
  have keep : Retains x.cpu.external d.cpu.external :=
    ((RunGuardCold.AnswerChannels.Fixed.retains before).trans kept).trans (RunGuardCold.AnswerChannels.Fixed.retains after)
  have pre := FsRun.SameChannels.of_files (RunGuardCold.AnswerChannels.Fixed.files before)
  have post := FsRun.SameChannels.of_files (RunGuardCold.AnswerChannels.Fixed.files after)
  apply history.retained seen le inside (w := w)
  · intro q u _ _ old f
    have ne : q ≠ i := fun eq => dead (by
      have live := old.alive m (by omega) (Nat.le_refl _)
      rw [atD,eq] at live
      exact live)
    rw [atX,atD]
    exact ((post.fd q f).symm.trans (others q ne f)).trans (pre.fd q f).symm
  · rw [atD]; exact rt
  · rw [atX,atD]; exact keep.files
  · intro t lo hi
    rw [atD]
    exact (steps t lo hi).2.2
  · have old := history.copy
    rw [atX] at old
    rw [atD]
    exact old.retains rt keep
  · have old := history.service
    rw [atX] at old
    rw [atD]
    exact old.retains rt keep
  · intro q f orig _ _
    have ne : q ≠ i := fun eq => dead (by
      have live := original_live orig
      rw [atD,eq] at live
      exact live)
    rw [atX,atD]
    apply low_of_word
    exact ((post.fd q f).symm.trans (others q ne f)).trans (pre.fd q f).symm

theorem Fixed.passSpan (history : Fixed a (traceWith e sig b) k)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (atX : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (inside : BlockFrame.Interior (traceWith e sig b) k m)
    (path : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt d.cpu.external)) k x m d)
    (same : FsRun.SameChannels x.cpu.external d.cpu.external) :
    Fixed a (traceWith e sig b) m := by
  obtain ⟨_,atD,steps⟩ := path.traced atX cov
  have le := SlotModel.FaultDispatch.RolesCut.span_le path
  refine history.frame_span seen le inside ?_ (by rw [atX,atD]; exact same)
  intro p boot
  have usedK : ramReadU32 (traceWith e sig b k).cpu.external (Transport.pipeAddr link p) = 1 := by
    obtain ⟨_,_,start,_,continuous⟩ := boot
    exact continuous k start (Nat.le_refl _)
  have hu : ramReadU32 x.cpu.external (Transport.pipeAddr link p) =
      ramReadU32 d.cpu.external (Transport.pipeAddr link p) := same.used ⟨p,boot.1⟩
  have usedD : ramReadU32 d.cpu.external (Transport.pipeAddr link p) = 1 := by
    rw [← hu,← atX]
    exact usedK
  have usedL : ramReadU32 (traceWith e sig b m).cpu.external (Transport.pipeAddr link p) = 1 := by
    rw [atD]
    exact usedD
  apply SlotModel.FsRecovery.Close.continuousOn (U := UsedAt d.cpu.external) boot.1 usedD _ usedL
  intro t lo hi
  exact (steps t lo hi).2.2

theorem Fixed.passRetain (history : Fixed a (traceWith e sig b) k)
    (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (atX : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (inside : BlockFrame.Interior (traceWith e sig b) k m)
    (path : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt d.cpu.external)) k x m d)
    (rt : FsRun.RuntimeTables w d.cpu.external)
    (files : SlotModel.FsRecovery.Close.Survivors x.cpu.external d.cpu.external)
    (copy : ProcessFiles.Copyable d.cpu.external)
    (service : ServiceNoFile.Safe d.cpu.external)
    (peers : ∀ q u, u < m → BlockFrame.Guard (traceWith e sig b) q u m → ∀ f,
      ramReadU32 d.cpu.external (Transport.fdAddr link q f) =
        ramReadU32 x.cpu.external (Transport.fdAddr link q f))
    (slots : ∀ (q : Slot) (f : Fin 32), Transport.original link (traceWith e sig b) m q →
      Transport.endpoint q.val f.val ≠ 0 →
      (∀ u, u < m → Call a (traceWith e sig b) q u → ¬ Rebinds (traceWith e sig b u) f.val) →
      ramReadU32 d.cpu.external (Transport.fdAddr link q f) =
        ramReadU32 x.cpu.external (Transport.fdAddr link q f)) :
    Fixed a (traceWith e sig b) m := by
  obtain ⟨_,atD,steps⟩ := path.traced atX cov
  have le := SlotModel.FaultDispatch.RolesCut.span_le path
  apply history.retainedKeep seen le inside (w := w)
  · intro q u _ lt old f
    rw [atX,atD]
    exact peers q u lt old f
  · rw [atD]; exact rt
  · rw [atX,atD]; exact files
  · intro p small usedL
    apply SlotModel.FsRecovery.Close.continuousOn (U := UsedAt d.cpu.external) small
      (by rw [atD] at usedL; exact usedL) _ usedL
    intro t lo hi
    exact (steps t lo hi).2.2
  · rw [atD]; exact copy
  · rw [atD]; exact service
  · intro q f orig nz hist
    rw [atX,atD]
    exact low_of_word (slots q f orig nz hist)

end Kernel.Proofs.Direct.ProcessDescriptors
