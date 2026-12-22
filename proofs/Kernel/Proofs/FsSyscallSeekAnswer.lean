import Kernel.Proofs.FsSyscallSeekFrames
import Kernel.Proofs.FsSyscallCloseAnswer
import Kernel.Proofs.ProcessDescriptorsAnswer
import Kernel.Proofs.ProcessDescriptorsPid

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records TableBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep ScheduledAnswer)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll UsedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {i : Fin 16} {ip : Addr} {j k l n : Nat}

theorem seek_resource {p : Addr} (hp : Assembly.Slice.ResourceBytes p) : SeekKeep i p := by
  refine seek_low hp.records.input (hp.call i) ?_ ?_
  · unfold FsRecovery.Close.OutsideTable
    unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega
  · unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega

variable [Kernel.Proofs.NetworkConfig]

theorem SeekRun.post (h : SeekRun w e sig b j i ip k a l d)
    (call : IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (body : Span e sig (RunGuardCold.Altered.Step w e sig) k a l d) (len : j+1+1 ≤ l) :
    ∃ r, RunGuardCold.Altered.Post w e sig b j i ip r 1 l d := by
  obtain ⟨_,c,x,hist,avoid,_,_,_,_,kp,dk,rd,kd,kp2,dk2,done⟩ := h.route
  have ent := h.entry
  have o := ent.origin
  have keep : Kept a d := kp.trans kp2
  have data : DataKept a d := dk.trans dk2
  have steps : Span e sig (KernelChecked w e sig) k a l d :=
    (hist.map fun _ _ _ _ _ t => t.request.kernel).trans (avoid.map fun _ _ _ _ _ t => t.1.kernel)
  have pt : Frame BootPT.area a.cpu.external d.cpu.external := fun p hp =>
    (h.tables p hp).trans (ent.frame p (Direct.Inputs.tables hp)).symm
  have sel := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rd,kd,sel.system.transfer keep.regs,rd.image sel.image pt,keep.root.trans sel.root,
      KernelChecked.memory steps sel.ready rd keep sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have sa := Finished.answer ent done seld (data.ordinary ent.data)
  have rt : RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
  have fields : Frame TableBytes a.cpu.external d.cpu.external := done.fields
  have rtd : RuntimeTables w d.cpu.external :=
    rt.fields fields fun p lo hi _ => rd.present p (Records.input ⟨by omega,by omega⟩)
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles1,ch1⟩ := call.pidRegistry (.zero _ _) ch
  have fix1 := ProcessDescriptors.Fixed.pidRegistry call (.zero _ _) src.user.system.fixed
  have state : Kernel.Proofs.Registry.ChannelState (traceWith e sig b) (j+1) owner :=
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,roles1,ch1⟩
  have fixedPre : Span e sig RunGuardCold.AnswerChannels.Fixed (j+1) (traceWith e sig b (j+1)) k a :=
    pre.map fun _ _ _ _ _ t => ⟨.inl t.roleFrame,t.skip,t.files⟩
  have fixedHist : Span e sig RunGuardCold.AnswerChannels.Fixed k a _ c :=
    hist.map fun _ _ _ _ _ t => ⟨.inl (t.request.guards.mono fun _ hp => .inr hp),t.skip,t.files⟩
  have passAvoid : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt d.cpu.external)) _ c l d :=
    avoid.map fun _ _ _ _ _ t => ⟨.inl (t.1.frame.mono fun _ hp => .inl hp),t.2,
      fun q _ now => FsRecovery.Close.NoAllocationOn.ofFrame (U := fun _ => True)
        (t.1.frame.mono fun _ hp => .inr hp) q trivial now⟩
  have path := (RunGuardCold.AnswerChannels.Fixed.pass (U := UsedAt d.cpu.external) fixedPre).trans
    ((RunGuardCold.AnswerChannels.Fixed.pass (U := UsedAt d.cpu.external) fixedHist).trans passAvoid)
  have retains := (RunGuardCold.AnswerChannels.Fixed.retains fixedPre).trans
    (FsRecovery.Close.Retains.of_frame fields)
  have channels := RunGuardCold.AnswerChannels.throughSweep state rfl call.covered path retains rtd
  have clocks := (pre.map (Q := BlockFrame.PrivilegedTick)
    fun _ _ _ _ _ hit => (hit.tick b).kernel).trans
    (steps.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.priv.1)
  have span := BlockFrame.KernelSpan.span rfl call.covered clocks (fun hit => hit)
  have fixL := fix1.passSpan ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩ rfl call.covered span.inside path
    ((FsRun.SameChannels.of_files (RunGuardCold.AnswerChannels.Fixed.files fixedPre)).trans
      (FsRun.TableBytes.channels fields))
  refine ⟨_,⟨k,a,pre,ent,body⟩,len,sa,(sa.state i).trans o.runnable,
    (SysTransition.same_current sa.answer.guards).trans o.current,⟨owner,channels.channels⟩,rtd,?_,
    h.peers src.peers,fixL⟩
  intro p hp
  exact (h.driver p hp).trans (call.call.frame p hp.input).symm

theorem SeekRun.resources (h : SeekRun w e sig b j i ip k a l d)
    (call : IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (body : Span e sig (RunGuardCold.Altered.Step w e sig) k a l d)
    (tables : RuntimeTables w d.cpu.external) : Assembly.Slice.UserResources w d := by
  have hw := h.entry.selected.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have fin := SlotModel.Schedule.resourceKernel hw mid.1 mid.2
    (body.map fun _ _ _ _ _ t => t.kernel)
  exact res.keep tables fin (h.keep.mono fun _ hp => seek_resource hp)

end Kernel.Proofs.Direct.SlotModel.SysSeek
