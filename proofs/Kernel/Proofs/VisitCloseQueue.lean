import Kernel.Proofs.AssemblyLocalCloseSeek
import Kernel.Proofs.AssemblyQueueRow

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.ProcessRun (fdBytes)
open SlotModel.FsRecovery.SysClose (Keep keep_mid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem closeIndices (i : Fin 16) {p : Addr} (hp : EgressRun.TxIndices p) : Keep i p := by
  have := i.isLt
  unfold EgressRun.TxIndices Window at hp
  have inp : Inputs p := SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  have out : SlotModel.SysTransition.OutsideCall i p := by
    unfold SlotModel.SysTransition.OutsideCall Schedule.OutsideTF Window
    rw [Schedule.procTF_nat]
    omega
  exact keep_mid inp out (by omega) (by omega)

theorem closeQueue [Kernel.Proofs.NetworkConfig] : QueueRow (fun r _ _ _ => r = 5) AnswerStop := by
  intro w e sig b j i n ip entry call ok qc
  have old := entry.backedVisit.forgetBacking
  have hw := entry.here.boot.1
  have nr : regRax (traceWith e sig b j).cpu = 5 := BitVec.eq_of_toNat_eq (by simpa using ok)
  obtain ⟨m,pos,path⟩ := SlotModel.FsRecovery.SysClose.Replay.closeTyped call entry.src nr
  have phys := ordinaryCallPlan old (debugProtection entry.here.boot) path fun s => s
  refine ⟨m,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,k,a,pre,body,len,run⟩
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨r,post⟩ := run.post call entry.src pre body len nr
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 l d :=
    ⟨entry.here,entry.src,chk,call,post⟩
  have ready := pk.ready (by decide) (run.resources call entry.src pre body post.tables)
  have priv : d.cpu.CPL = 0 := ready.selected.ready.core.priv
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    run.guards.mono fun _ hp => .inr hp
  have gpath : Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l d :=
    (pre.map fun _ _ _ _ _ s => SlotModel.SysTransition.PidStep.guarded s hw).trans
      (body.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.guarded s hw)
  refine ⟨⟨r,ready⟩,transferHeld entry.src (by rw [nr]; decide) (old.cut span).actual priv
    roles (fun _ ne => run.held ne),entry.answerLocal span priv ready.runnable roles
      (fun _ ne => run.held ne) ?_ run.driver ?_,?_⟩
  · exact fun _ ne => run.keep.mono fun _ hp => (closeSeekPeer ne hp).1
  · exact run.keep.mono fun _ hp => (closeSeekFilter i hp).1
  · apply (qc.entry entry).quiet entry.here.boot gpath (fun s => s.toQuietCpu)
    · intro p hp
      refine (run.driver p hp).trans (entry.log.frame p (.inl ?_)).symm
      have := hp.range
      change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
      omega
    · intro p hp
      refine (run.keep p (closeIndices i hp)).trans (entry.log.frame p (.inl ?_)).symm
      change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
      unfold EgressRun.TxIndices Window at hp
      omega

end Kernel.Proofs.Direct.NetRun.DenialVisit
