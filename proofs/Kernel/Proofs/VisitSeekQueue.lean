import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.AssemblyLocalCloseSeek

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.EgressRun (TxIndices)
open SlotModel.SysTransition (OutsideCall)
open SlotModel.SysSeek (SeekKeep seek_mid)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem seekQueueIndices (i : Fin 16) {p : Addr} (hp : TxIndices p) : SeekKeep i p := by
  have := i.isLt
  unfold TxIndices Window at hp
  have inp : Inputs p := SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)
  have out : OutsideCall i p := by
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  exact seek_mid inp out (by omega) (by omega)

theorem seekQueue [Kernel.Proofs.NetworkConfig] : QueueRow (fun r _ _ _ => r = 6) AnswerStop := by
  intro w e sig b j i n ip entry call ok cut
  have old := entry.backedVisit.forgetBacking
  have hb := entry.here.boot
  have nr : regRax (traceWith e sig b j).cpu = 6 := BitVec.eq_of_toNat_eq (by simpa using ok)
  obtain ⟨m,pos,path⟩ := SlotModel.SysSeek.Replay.seekTyped call entry.src nr
  have phys := ordinaryCallPlan old (debugProtection entry.here.boot) path fun s => s
  refine ⟨m,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,k,a,pre,body,len,run⟩
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨r,post⟩ := run.post call entry.src pre body len
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 l d :=
    ⟨entry.here,entry.src,chk,call,post⟩
  have ready := pk.ready (by decide) (run.resources call entry.src pre body post.tables)
  have priv : d.cpu.CPL = 0 := ready.selected.ready.core.priv
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    run.guards.mono fun _ hp => .inr hp
  have quiet : Span e sig (RunService.QuietCpu e sig) (j+1) (traceWith e sig b (j+1)) l d :=
    (pre.map (Q := RunService.QuietCpu e sig)
      fun _ _ _ _ _ s => RunService.QuietCpu.dispatch s.dispatch).trans
      (body.map fun _ _ _ _ _ s => (s.guarded hb.1).toQuietCpu)
  have indices : Frame TxIndices (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
    intro p hp
    refine (run.keep p (seekQueueIndices i hp)).trans (entry.log.frame p (.inl ?_)).symm
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold TxIndices Window at hp
    omega
  have queue : QueueCut e sig b l d :=
    (cut.entry entry).quiet hb quiet (fun h => h) post.driver indices
  refine ⟨⟨r,ready⟩,transferHeld entry.src (by rw [nr]; decide) (old.cut span).actual priv
    roles (fun _ ne => run.held ne),entry.answerLocal span priv ready.runnable roles
      (fun _ ne => run.held ne) ?_ run.driver ?_,queue⟩
  · exact fun _ ne => run.keep.mono fun _ hp => (closeSeekPeer ne hp).2
  · exact run.keep.mono fun _ hp => (closeSeekFilter i hp).2

end Kernel.Proofs.Direct.NetRun.DenialVisit
