import Kernel.Proofs.ProcessFileBytesIntervals
import Kernel.Proofs.ProcessFileBytesPeers
import Kernel.Proofs.ProcessFilePoolReplySpec
import Kernel.Proofs.ProcessFilesResult
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (RepliedW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

variable {s : TraceStates} {i t j n : Nat} {ip : Addr} {v : Slot}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem Published.visit (pub : Published s i t) (lt : t < j)
    (tail : Backward s t j) : Visit s i j := by
  intro u pos live
  have rest := tail u pos live
  have bound := Nat.le_of_lt lt
  obtain ⟨same,present,_⟩ := rest t (Nat.le_refl _) bound
  obtain ⟨gen,untouched⟩ := pub.2 u pos present
  by_cases wrote : ∃ p o, Hit s i t p o u pos
  · obtain ⟨p,o,hit⟩ := wrote
    exact .inr ⟨t,p,o,lt,hit,gen.trans same,rest⟩
  refine .inl ⟨(untouched fun p o hit => wrote ⟨p,o,hit⟩).trans rest bound,?_⟩
  intro l p o _ hit
  obtain rfl := ProcessFiles.unique hit.applied pub.1
  exact wrote ⟨p,o,hit⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Throughout.backwardOfEnd (h : Throughout s i j) (le : i ≤ j)
    (fs : RamfsInv FsRun.poolWords (s j).cpu.external) : Backward s i j := by
  have fr := (h.interval le (Nat.le_refl _)).tables
  have rev : Frame FsRun.Metadata (s j).cpu.external (s i).cpu.external :=
    fun p hp => (fr p (.inl hp)).symm
  exact (h.preserves le (RamfsInv.of_agreeOn (FsRun.metadata_agreement rev) fs)).2

theorem afterReply (answer : ProcessFilePool.WideAnswer) (schedule : ResumeAnswer)
    (ent : PhysicalEntry LiveQueueVisits w e sig b i v)
    (call : IssuedCall w e sig b i v n ip)
    (rp : RepliedW w e sig b i v ip t (traceWith e sig b t))
    (nb : (view (traceWith e sig b t)).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (long : i+1+1 ≤ t) (cov : CoveredPrefix e sig b j)
    (adj : Adjacent (traceWith e sig b) i j) (le : t ≤ j) :
    Backward (traceWith e sig b) t j := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have plan := answer (cost := 1) call.env ent.here ent.src chk call rp long nb
  have atT := cov.mono le
  obtain ⟨m,d,span,bound,_,elapsed,⟨pick,res⟩,_,peerFrame,_⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl atT (fun h => h.1.1.1.kernel.priv.1)
      le adj.later
  obtain ⟨_,actual,steps⟩ := span.traced rfl atT
  have frames : Throughout (traceWith e sig b) t m :=
    fun k lo hi => ⟨(steps k lo hi).2.1,(steps k lo hi).2.2⟩
  have stopped : Stopped w e sig b i v m d :=
    ⟨⟨_,pick.ready (by decide) res⟩,fun _ ne =>
      (RunGuardCold.Fresh.FreshKeepW.held peerFrame ne).mono fun _ hp => hp.held⟩
  have fs : RamfsInv FsRun.poolWords (traceWith e sig b m).cpu.external := by
    rw [actual]
    exact res.tables.boot.fs
  exact (frames.backwardOfEnd (by omega) fs).trans
    (schedule ent stopped actual cov (by omega) bound adj) bound

end Kernel.Proofs.Direct.ProcessFileBytes
