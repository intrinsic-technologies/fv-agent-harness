import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessOutsideDenied
import Kernel.Proofs.ProcessOutsideGetpid
import Kernel.Proofs.ProcessOutsideSeek

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.Schedule (ParkedBytes stateWord)
open ProcessView (link)
open ProcessOutside (FileTick Stopped)

theorem Exclusive.simpleVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d) (other : p ≠ 1)
    (which : let s := Checked.Execution.traceWith e sig b
             let nr := ProcessView.nr s d
             nr = 6 ∨ nr = 31 ∨ Assembly.Slice.Refused nr s d ∨
               ProcessFiles.CheckedNumber nr ∧
                 ProcessRun.field (s d) p ProcessRun.lm.procFsCapOff = 0)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨entry,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  let s := Checked.Execution.traceWith e sig b
  have plan : Resume.PrefixPlan e sig FileTick (d+1) (s (d+1)) (Stopped w e sig b d p) := by
    rcases which with seek | pid | refused | ⟨number,cap⟩
    · exact ProcessOutside.seekWithPeers entry issued seek
    · exact ProcessOutside.pidWithPeers entry issued pid
    · exact ProcessOutside.refusedWithPeers entry issued refused
    exact ProcessOutside.denyWithPeers entry issued number cap
  have stop : (s j).cpu.CPL = 3 := by
    rw [sim.state cov] at user
    exact user
  have early {t x} (path : Span e sig FileTick (d+1) (s (d+1)) t x) : t ≤ j := by
    apply Nat.le_of_not_lt
    intro late
    have kernel : (s j).cpu.CPL = 0 :=
      ((path.traced rfl entry.here.covered).2.2 j lt late).1
    rw [stop] at kernel
    contradiction
  rcases plan (j+1) (Nat.le_succ_of_le lt) with
    ⟨t,x,path,_,⟨_,ready⟩,peer⟩ | ⟨x,path⟩
  · have pre := sim.state (cov.mono (Nat.le_of_lt lt))
    rw [pre] at run old
    have frame := path.fold
      (fun _ y => Frame FsRun.TableBytes (s d).cpu.external y.cpu.external)
      (issued.call.frame.mono fun _ hp => hp.records.input)
      (fun _ _ _ _ before _ tick => before.trans tick.2.1)
    have state : stateWord x.cpu.external 1 = 1 :=
      ((peer 1 (Ne.symm other)).load (n := 32) ((ParkedBytes.state 1).mono
        fun _ hp => .inr hp)).trans run
    have lo := path.fold (fun u _ => d < u) (Nat.lt_succ_self d)
      (fun _ _ _ _ before _ _ => Nat.lt_succ_of_lt before)
    exact Exclusive.throughApproach keep (ProcessSwitch.approachAnswer ready) state lo (early path)
      cov user gap live (old.tables frame)
  exact (Nat.not_succ_le_self j (early path)).elim

end Kernel.Proofs.Direct.ChildCreate
