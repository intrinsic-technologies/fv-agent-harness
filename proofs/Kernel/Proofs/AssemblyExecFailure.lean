import Kernel.Proofs.FamilyExecSlotCleanup
import Kernel.Proofs.FamilyExecSlotOrphan
import Kernel.Proofs.AssemblyPhysicalFamily

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep cleanupCost)
open Assembly.Slice (ExitedStop)
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.NetRun.Denial (LiveKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f z : PlatformState} {k j n l t : Nat} {ip : Addr} {o : StepObs}

theorem ExecReturned.exitOnPhysical (r : ExecReturned w e sig i f t z n d)
    (v : ExecFailed w e sig b i j a l f) (h : ExecOrphan w e sig i l f t z)
    (cut : CommitInput w e sig b k i ip j a)
    (span : Span e sig (PhysicalTick VisitInvariant w e sig b) l f n d) :
    ExitedStop w e sig b k i n d := by
  obtain ⟨_,_,_,here,_,path,_⟩ := v.toExecKernelVisit.historyFrom cut
  have hb := here.boot
  have pre := path.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit => hit.1.step
  have post := span.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit =>
    hit.transport.1.1.1.1.step
  have edges := (here.inv.1.trans pre).trans post
  obtain ⟨cov,atD,_⟩ := span.traced v.state v.covered
  have len := span.fold (fun q _ => l ≤ q) (Nat.le_refl _)
    fun _ _ _ _ old _ _ => Nat.le_succ_of_le old
  obtain ⟨idx,le,user⟩ := v.seen
  obtain ⟨_,_,scan,_,_,fr⟩ := r.route
  have res := r.resources v h hb
  obtain ⟨common,reg,prior,image⟩ := r.commons v h hb res (fun live => ((FaultDispatch.exitLive h.entry scan.mem fr i).mp live).1 rfl)
  refine ⟨⟨hb,cov,atD,edges,⟨idx,Nat.le_trans le len,user⟩,r.ready,
    .inl ⟨.inl rfl,r.kernel⟩,r.kept.root.trans h.entry.root,
    RunGuardCold.exitRestoreRoot execExitStack h.entry (scan.mem.trans fr),
    FaultDispatch.exitOwnerNone execExitStack h.entry scan.mem fr (v.ownsFrom cut),
    (fun _ no => nomatch no),h.entry.machine.system.transfer r.kept.regs,image,?_,
    (h.entry.data.trans r.data).ordinary v.data,prior,(fun _ no => nomatch no),reg,common,res,
    FaultDispatch.exitPeers execExitStack h.entry scan.mem fr (cut.others (.ofHeader v.header))⟩,
    r.schedule,fun hl => ((FaultDispatch.exitLive h.entry scan.mem fr i).mp hl).1 rfl⟩
  rw [r.data.debugctl]
  exact h.entry.machine.off

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
