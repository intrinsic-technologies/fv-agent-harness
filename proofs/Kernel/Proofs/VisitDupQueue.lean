import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitDupFile

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.RunGuardCold.Fresh (CallerPrivate FreshKeepW)
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

theorem dup2Queue : QueueRow (fun r _ _ _ => r = 28) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip entry call ok queues
  have nr : regRax (traceWith e sig b j).cpu = 28 := BitVec.eq_of_toNat_eq (by simpa using ok)
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨m,pos,path⟩ := dup2Typed entry.here entry.src chk call nr
  have start := entry.backedVisit.forgetBacking
  have phys := ordinaryCallPlan start (debugProtection entry.here.boot) path fun s => s.2
  refine ⟨m,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,r,pk,res,kept⟩
  have ans := pk.ready (R := Assembly.Slice.UserResources w) (by decide) res
  have priv := ans.selected.ready.core.priv
  have fr : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external := by
    apply kept.mono
    rintro p ⟨⟨inp,out,low | mid | high⟩,off⟩
    · refine dup2Keep_low inp out ?_ low
      unfold CallerPrivate Window at off
      unfold FsRecovery.Close.OutsideTable
      omega
    · exact dup2Keep_mid inp out (by omega) (by omega)
    · unfold BootPT.area at high
      exact dup2Keep_high inp out (by omega)
  obtain ⟨_,_,pre,_,body⟩ := pk.post.route
  have hw := entry.here.boot.1
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hw).trans
    (body.map fun _ _ _ _ _ s => s.guarded hw)
  refine ⟨⟨r,ans⟩,transferHeld entry.src (by rw [nr]; decide) (start.cut span).actual priv
    ((Dup2Keep.guards kept).mono fun _ hp => .inr hp) (fun _ ne => Dup2Keep.held kept ne),
    entry.freshLocal span priv ans.runnable fr ?_,
    queues.fresh entry guarded (fun s => s.toQuietCpu) fr⟩
  apply kept.mono
  intro p hp
  unfold Window at hp
  refine dup2Keep_mid (Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ (by omega) (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
