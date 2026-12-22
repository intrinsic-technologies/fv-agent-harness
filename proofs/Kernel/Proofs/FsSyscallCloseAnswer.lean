import Kernel.Proofs.FsSyscallCloseFrames
import Kernel.Proofs.FsRecoverySysCloseRetained
import Kernel.Proofs.AssemblyRow
import Kernel.Proofs.ProcessDescriptorsAnswer
import Kernel.Proofs.ProcessDescriptorsPid
import Kernel.Proofs.ProcessDescriptorsClose

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables poolWords Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh AtSchedule raxCell
  IssuedCall PidStep ScheduledAnswer)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt UsedBytes NoAllocation
  NoAllocationOn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {i : Fin 16} {ip : Addr} {j k l n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem used_back {v z : View} {x : View} (ex : Exit x i 0x123ff18 0x200cae poolWords v)
    (ram : z.ram = memStore v.ram (raxCell i) (result x i)) (mz : Matches z (view d)) (q : Fin 4)
    (used : UsedAt d.cpu.external q) : UsedAt (closedRam x i) q := by
  have fr : Frame (UsedBytes (fun _ => True)) v.ram d.cpu.external := by
    have store : Frame (UsedBytes (fun _ => True)) v.ram z.ram := by
      rw [ram]
      have ra := SysTransition.rax_nat i
      intro p hp
      obtain ⟨u,_,win⟩ := hp
      have := u.isLt
      have := i.isLt
      unfold BootRow Window at win
      apply (Linked.store_frame v.ram (raxCell i) (result x i) (by omega)).outside
      simp only [outside_cons,outside_nil]
      omega
    exact store.trans (mz.mem.mono fun _ hp => UsedBytes.input hp)
  have back := FsRecovery.Close.NoAllocationOn.ofFrame fr q trivial used
  rw [ex.ram] at back
  exact back

theorem CloseRun.post (h : CloseRun w e sig b j i ip k a l d)
    (call : IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (body : Span e sig (RunGuardCold.Altered.Step w e sig) k a l d) (len : j+1+1 ≤ l)
    (nr : regRax (traceWith e sig b j).cpu = 5) :
    ∃ r, RunGuardCold.Altered.Post w e sig b j i ip r 1 l d := by
  obtain ⟨_,c,x,y,hist,avoid,fresh,hd,_,_,kp,dk,rd,kd,kp2,dk2,z,v,sch,tz,ex,ram,mz⟩ := h.route
  have ent := h.entry
  have o := ent.origin
  have fd : x.regs[6] = SysTransition.saved y 0x248 := (hd.args 0).2.1
  have done : Dispatched w i (view a) y z :=
    ⟨sch,tz,by rw [ram]; exact SysClose.guards fresh hd ex,x,v,hd,fd.trans fresh.arguments.2.1,ex,ram,
      by rw [ram]; exact saved_words fresh hd ex⟩
  have s := scheduled o fresh done mz
  obtain ⟨_,x',_,_,_,_,_,_,_,_,ans⟩ := s.execution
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
  have sa : ScheduledAnswer w e (traceWith e sig b) j i (result x' i) d := by
    refine ⟨seld,data.ordinary ent.data,ans.toAtSchedule,?_,ans.guards⟩
    intro t ht
    have word := ans.words t ht
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
    exact word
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
      fun q hq now => FsRecovery.Close.NoAllocationOn.ofFrame
        (U := UsedAt (closedRam x i)) (t.1.frame.mono fun _ hp => .inr hp) q
        (used_back ex ram mz q hq) now⟩
  have path := (RunGuardCold.AnswerChannels.Fixed.pass (U := UsedAt d.cpu.external) fixedPre).trans
    ((RunGuardCold.AnswerChannels.Fixed.pass (U := UsedAt d.cpu.external) fixedHist).trans passAvoid)
  have retains := (RunGuardCold.AnswerChannels.Fixed.retains fixedPre).trans s.retains
  have channels := RunGuardCold.AnswerChannels.throughSweep state rfl call.covered path retains s.tables
  have preSame := FsRun.SameChannels.of_files (RunGuardCold.AnswerChannels.Fixed.files fixedPre)
  have clocks := (pre.map (Q := BlockFrame.PrivilegedTick)
    fun _ _ _ _ _ hit => (hit.tick b).kernel).trans
    (steps.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.priv.1)
  have span := BlockFrame.KernelSpan.span rfl call.covered clocks (fun hit => hit)
  have caller := BlockFrame.Mutator.issue (show j < l by omega) call.start.origin.entered (by
    change (regRax (traceWith e sig b j).cpu).toNat ∈ _
    rw [nr]
    decide) span
  have fixL := fix1.passRetain ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩ rfl call.covered span.inside path
    s.tables retains.files (fix1.copy.retains s.tables retains)
    (fix1.service.retains s.tables retains)
    (fun q _ lt old f => (s.others (.inl (caller.other lt old))).trans (preSame.fd q f).symm)
    (fun q f _ _ hist => by
      have ne : q ≠ i ∨ f.val ≠ (regRdi (traceWith e sig b j).cpu).toNat := by
        by_cases hq : q = i
        · subst hq
          right
          intro eq
          apply hist j (by omega) call.start.origin.entered
          unfold ProcessDescriptors.Rebinds
          have n5 : (traceWith e sig b j).cpu.GPR[0].toNat = 5 := by
            change (regRax (traceWith e sig b j).cpu).toNat = 5
            rw [nr]; rfl
          rw [n5]
          exact eq.symm
        · exact .inl hq
      exact (s.others ne).trans (preSame.fd q f).symm)
  refine ⟨_,⟨k,a,pre,ent,body⟩,len,sa,(sa.state i).trans o.runnable,
    (SysTransition.same_current ans.guards).trans o.current,⟨owner,channels.channels⟩,s.tables,?_,
    h.peers src.peers,fixL⟩
  intro p hp
  exact (h.driver p hp).trans (call.call.frame p hp.input).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem resource_keep {p : Addr} (hp : Assembly.Slice.ResourceBytes p) : Keep i p := by
  refine keep_low hp.records.input (hp.call i) ?_ ?_
  · unfold Close.OutsideTable
    unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega
  · unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega

theorem CloseRun.resources (h : CloseRun w e sig b j i ip k a l d)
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
  exact res.keep tables fin (h.keep.mono fun _ hp => resource_keep hp)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
