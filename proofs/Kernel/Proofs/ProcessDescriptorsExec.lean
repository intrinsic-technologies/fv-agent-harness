import Kernel.Proofs.ServiceNoFileRetain
import Kernel.Proofs.ProcessChildrenRetain
import Kernel.Proofs.ProcessDescriptorsKeep
import Kernel.Proofs.FamilyExecCommitChannels

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables TableBytes Records)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Exit UsedAt NoAllocation Retains)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (ExecSweepTick execSweepRoom)

variable {a' : KernelArtifact} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l : Nat} {y z : View}

theorem Fixed.execSweep (path : Span e sig
    (ExecSweepTick i (UsedAt (SlotModel.FsRecovery.Close.output y true 0x123fe98 i)) w e sig) k a l c)
    (state : traceWith e sig b k = a) (covered : CoveredPrefix e sig b k)
    (h : Fixed a' (traceWith e sig b) k) (seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3)
    (caller : BlockFrame.Mutator (traceWith e sig b) i k)
    (start : Matches y (view a)) (tables : RuntimeTables w y.ram)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) (finish : Matches z (view c))
    (excl : ∀ f : Fin 32, ¬ ∀ u, u < l → Call a' (traceWith e sig b) i u →
      ¬ Rebinds (traceWith e sig b u) f.val) :
    Fixed a' (traceWith e sig b) l := by
  obtain ⟨_,atEnd,steps⟩ := path.traced state covered
  have le : k ≤ l := path.fold (fun j _ => k ≤ j) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  have pre : Frame TableBytes (traceWith e sig b k).cpu.external y.ram := by
    rw [state]
    exact fun p hp => (start.mem p (Records.input (TableBytes.records hp))).symm
  have post : Frame Records z.ram (traceWith e sig b l).cpu.external := by
    rw [atEnd]
    exact finish.mem.mono fun _ hp => Records.input hp
  have tab := post.mono (Q := TableBytes) fun _ hp => TableBytes.records hp
  have retained := ((Retains.of_frame pre).trans (out.effect.retains execSweepRoom)).trans
    (Retains.of_frame tab)
  have latest := (out.effect.runtime execSweepRoom tables).frame post
  have privileged := BlockFrame.KernelSpan.span state covered path (fun hit => hit.1.kernel.priv.1)
  have current := caller.extend le privileged
  refine h.retainedKeep seen le privileged.inside ?_ latest retained.files ?_ ?_ ?_ ?_
  · intro q u _ lt old f
    have ne := current.other lt old
    have e1 := (FsRun.TableBytes.channels pre).fd q f
    have e2 := (FsRecovery.same_entry (out.effect.other execSweepRoom ne f)).2
    have e3 := (FsRun.TableBytes.channels tab).fd q f
    exact e3.symm.trans (e2.trans e1.symm)
  · intro p small usedL
    apply SlotModel.FsRecovery.Close.continuousOn (U := UsedAt (traceWith e sig b l).cpu.external)
      small usedL _ usedL
    intro j lo hi q used
    apply ExecSweepTick.noAlloc (steps j lo hi) q
    rw [← out.ram]
    exact NoAllocation.of_frame tab q used
  · exact h.copy.retains latest retained
  · exact h.service.retains latest retained
  · intro q f _ _ hist
    have ne : q ≠ i := fun eq => excl f (eq ▸ hist)
    apply low_of_word
    have e1 := (FsRun.TableBytes.channels pre).fd q f
    have e2 := (FsRecovery.same_entry (out.effect.other execSweepRoom ne f)).2
    have e3 := (FsRun.TableBytes.channels tab).fd q f
    exact e3.symm.trans (e2.trans e1.symm)

end Kernel.Proofs.Direct.ProcessDescriptors
