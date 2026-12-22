import Kernel.Proofs.ChildBirthAppliedSpec
import Kernel.Proofs.ProcessFilesDupReady
import Kernel.Proofs.FsRecoverySysCloseReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildBirth
open ProcessFiles (dupResult)
open SlotModel SlotModel.FsRun.Dup2 SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records TableBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AnswerAt ScheduledAnswer)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

theorem dupCells : AppliedRoute 28 := by
  intro w e sig b j i n ip l entryAt call nr lt user
  obtain ⟨r,le,app,k,a,pre,ent,idx,c,x,y,rtc,hist,avoid,fresh,hd,mt,sel,kp,dk,rd0,kd0,
    kp0,dk0,z,_,ex,reply,vm⟩ := dupResult entryAt call nr lt (.inl user)
  have cov : CoveredPrefix e sig b r :=
    (avoid.traced (hist.traced ent.state ent.covered).2.1 (hist.traced ent.state ent.covered).1).1
  have plan := Registry.PC.Avoid.followOther (i := r) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd0 kd0 reply vm
  obtain ⟨m,d,span,bound,_,elapsed,rd,kd,kp1,dk1,_,t,⟨atS,ram⟩,mt'⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step (ReleaseP (UseSet (view c) i rtc.files)) w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have src := entryAt.src
  have body := avoid.trans tail
  have kp2 := kp0.trans kp1
  have dk2 := dk0.trans dk1
  have full : Span e sig (RunGuardCold.Altered.Step w e sig) k a m d :=
    (hist.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofHistory h).trans
      (body.map fun _ _ _ _ _ h => RunGuardCold.Altered.Step.ofAvoid h fun _ hp => .inl hp)
  have kept := replyKeep ent fresh hd mt ex ram mt'
  have words := replyWords fresh hd mt ex ram
  have ans : AnswerAt (traceWith e sig b) j i (view (traceWith e sig b (j+1))) z.regs[0] (view d) := by
    refine ⟨⟨mt'.pc.trans atS.pc,by rw [mt'.regs,atS.sp],by rw [mt'.regs,atS.tf],
      (mt'.mem.load (by direct_bounds)).trans atS.ret⟩,?_,Dup2Keep.guards kept⟩
    intro q hq
    have word := (words.transfer mt'.mem) q hq
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
  have keep := kp.trans kp2
  have data := dk.trans dk2
  have steps := full.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ h => h.kernel
  have pt : Frame BootPT.area a.cpu.external d.cpu.external := fun q hq =>
    ((Dup2Keep.tables kept) q hq).trans (ent.frame q (Direct.Inputs.tables hq)).symm
  have init := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rd,kd,init.system.transfer keep.regs,rd.image init.image pt,keep.root.trans init.root,
      SlotModel.KernelChecked.memory steps init.ready rd keep init.memory,
      by rw [data.debugctl]; exact init.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i z.regs[0] d :=
    ⟨seld,data.ordinary ent.data,ans⟩
  have rtd : RuntimeTables w d.cpu.external := by
    have rt' : RuntimeTables w t.ram := by
      rw [ram]
      exact SlotModel.FsRecovery.SysClose.returned_tables ex.runtime i _
    exact rt'.frame (mt'.mem.mono fun _ hp => Records.input hp)
  have channels := dup2VisitChannels src call pre hist body ex (replyFiles ram mt') rtd
  have fixL := dup2Fixed src call pre hist body ex (replyFiles ram mt') rtd (BitVec.eq_of_toNat_eq nr)
  have hw := init.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have fin := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have resources : Assembly.Slice.UserResources w d :=
    res.keep rtd fin (kept.mono fun _ hp => resource_dup2Keep hp)

  have order := app.order
  have post : RunGuardCold.Altered.Post w e sig b j i ip z.regs[0] 1 m d := by
    refine ⟨⟨k,a,pre,ent,full⟩,by omega,sa,(sa.state i).trans ent.origin.runnable,
      (SlotModel.SysTransition.same_current (Dup2Keep.guards kept)).trans ent.origin.current,
      channels,rtd,?_,Dup2Keep.peers kept src.peers,fixL⟩
    intro q hq
    exact ((Dup2Keep.driver kept) q hq).trans (call.call.frame q hq.input).symm
  have chk := (entryAt.log.user entryAt.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip z.regs[0] 1 m d :=
    ⟨entryAt.here,entryAt.src,chk,call,post⟩
  have preWrite : Frame TableBytes (traceWith e sig b r).cpu.external z.ram :=
    fun q hp => (vm.mem q (Records.input (TableBytes.records hp))).symm
  have write : Frame TableBytes z.ram t.ram := by
    rw [ram]
    exact SlotModel.FsRecovery.SysClose.write_frame _ _ _
  have after : Frame TableBytes t.ram d.cpu.external :=
    mt'.mem.mono fun _ hp => Records.input (TableBytes.records hp)
  exact ⟨r,m,d,z.regs[0],by omega,bound,app,preWrite.trans (write.trans after),
    pk.ready (by decide) resources⟩

end Kernel.Proofs.Direct.ChildBirth
