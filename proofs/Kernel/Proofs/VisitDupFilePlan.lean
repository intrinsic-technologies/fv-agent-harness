import Kernel.Proofs.ServiceNoFileDup
import Kernel.Proofs.ProcessChildrenDup
import Kernel.Proofs.VisitDupFileReply
import Kernel.Proofs.ProcessDescriptorsAnswer
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh AnswerAt AtDispatchEntry
  IssuedCall PidStep ScheduledAnswer)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k l n m : Nat}
  {x y z : View}

theorem dup2VisitChannels {tables : FdTables (view c).ram}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c)
    (body : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step
      (ReleaseP (UseSet (view c) i tables)) w e sig) l c m d)
    (ex : Dup2Exit w i (view c) tables z)
    (files : Frame Kernel.Proofs.Registry.fileBytes z.ram d.cpu.external)
    (rt : RuntimeTables w d.cpu.external) :
    ∃ owner, Direct.FsRun.Channels (traceWith e sig b) m owner := by
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles1,ch1⟩ := call.pidRegistry (.zero _ _) ch
  have state : Kernel.Proofs.Registry.ChannelState (traceWith e sig b) (j+1) owner :=
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,roles1,ch1⟩
  have fixedPre : Span e sig RunGuardCold.AnswerChannels.Fixed (j+1) (traceWith e sig b (j+1)) k a :=
    pre.map fun _ _ _ _ _ s => ⟨.inl s.roleFrame,s.skip,s.files⟩
  have fixedHist : Span e sig RunGuardCold.AnswerChannels.Fixed k a l c :=
    hist.map fun _ _ _ _ _ s => ⟨.inl (s.request.guards.mono fun _ hp => .inr hp),s.skip,s.files⟩
  have fixed := fixedPre.trans fixedHist
  have sweep : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt d.cpu.external)) l c m d :=
    body.map fun _ _ _ _ _ s => ⟨.inl (FsRecovery.Close.ReleaseStep.roles s),s.2,
      fun q hq => FsRecovery.Close.ReleaseStep.noAlloc s q
        (ex.used q (FsRecovery.Close.NoAllocation.ofFile files q hq))⟩
  have path := (RunGuardCold.AnswerChannels.Fixed.pass (U := UsedAt d.cpu.external) fixed).trans sweep
  have before := RunGuardCold.AnswerChannels.Fixed.files fixed
  refine ⟨owner,?_⟩
  rcases ex.chan with same | ⟨dd,old,exc,al⟩
  · have keep : Retains (traceWith e sig b (j+1)).cpu.external d.cpu.external :=
      ((retains_files before).trans same).trans (retains_files files)
    exact (RunGuardCold.AnswerChannels.throughSweep state rfl call.covered path keep rt).channels
  exact throughDup2Sweep state rfl call.covered path
    ((RetainsExcept.after (retains_files before) exc).then (retains_files files))
    (alias_files before al files) rt

theorem dup2Fixed {tables : FdTables (view c).ram}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c)
    (body : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step
      (ReleaseP (UseSet (view c) i tables)) w e sig) l c m d)
    (ex : Dup2Exit w i (view c) tables z)
    (files : Frame Kernel.Proofs.Registry.fileBytes z.ram d.cpu.external)
    (rt : RuntimeTables w d.cpu.external) (nr : regRax (traceWith e sig b j).cpu = 28) :
    ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) m := by
  have fix1 := ProcessDescriptors.Fixed.pidRegistry call (.zero _ _) src.user.system.fixed
  have fixedPre : Span e sig RunGuardCold.AnswerChannels.Fixed (j+1) (traceWith e sig b (j+1)) k a :=
    pre.map fun _ _ _ _ _ s => ⟨.inl s.roleFrame,s.skip,s.files⟩
  have fixedHist : Span e sig RunGuardCold.AnswerChannels.Fixed k a l c :=
    hist.map fun _ _ _ _ _ s => ⟨.inl (s.request.guards.mono fun _ hp => .inr hp),s.skip,s.files⟩
  have fixed := fixedPre.trans fixedHist
  have sweep : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt d.cpu.external)) l c m d :=
    body.map fun _ _ _ _ _ s => ⟨.inl (FsRecovery.Close.ReleaseStep.roles s),s.2,
      fun q hq => FsRecovery.Close.ReleaseStep.noAlloc s q
        (ex.used q (FsRecovery.Close.NoAllocation.ofFile files q hq))⟩
  have path := (RunGuardCold.AnswerChannels.Fixed.pass (U := UsedAt d.cpu.external) fixed).trans sweep
  have before := RunGuardCold.AnswerChannels.Fixed.files fixed
  have le := FaultDispatch.RolesCut.span_le path
  have survive : FsRecovery.Close.Survivors (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
    rcases ex.chan with same | ⟨dd,old,exc,_⟩
    · exact (((retains_files before).trans same).trans (retains_files files)).files
    · exact ((RetainsExcept.after (retains_files before) exc).then (retains_files files)).files
  have preSame := Direct.FsRun.SameChannels.of_files before
  have postSame := Direct.FsRun.SameChannels.of_files files
  have clocks := (pre.map (Q := BlockFrame.PrivilegedTick)
    fun _ _ _ _ _ hit => (hit.tick b).kernel).trans
    ((hist.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.request.kernel.priv.1).trans
    (body.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.kernel.priv.1))
  have span := BlockFrame.KernelSpan.span rfl call.covered clocks (fun hit => hit)
  have caller := BlockFrame.Mutator.issue le call.start.origin.entered (by
    change (regRax (traceWith e sig b j).cpu).toNat ∈ _
    rw [nr]
    decide) span
  have others (q : Fin 16) (f : Fin 32) (hq : q ≠ i) :
      ramReadU32 d.cpu.external (Transport.fdAddr Direct.FsRun.lm q f) =
        ramReadU32 (traceWith e sig b (j+1)).cpu.external (Transport.fdAddr Direct.FsRun.lm q f) := by
    have inside : ∀ r, r < 4 →
        FsRecovery.Close.Fixed i 0x123ff18 96 (Transport.fdAddr Direct.FsRun.lm q f + BitVec.ofNat 64 r) := by
      intro r hr
      have e := slot_low q f r hr
      have hqi : q.val ≠ i.val := fun b => hq (Fin.ext b)
      have := q.isLt
      have := i.isLt
      have := f.isLt
      unfold FsRecovery.Close.Fixed FsRecovery.Close.OutsideTable
      refine ⟨?_,?_,fun _ => ?_,?_,fun _ => ?_⟩ <;> rw [e] <;>
        first | (simp only [BitVec.reduceToNat]; omega) | omega
    have mid := LoaderSpan.word32 ex.frame _ inside
    exact (postSame.fd q f).symm.trans (mid.trans (preSame.fd q f).symm)

  refine fix1.passRetain ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩ rfl call.covered span.inside path rt
    survive ((ex.copy (fix1.copy.frame preSame) ex.raw).frame postSame)
    ((ex.service (fix1.service.frame preSame)).frame postSame)
    (fun q _ lt old f => others q f (caller.other lt old)) (fun q f _ _ hist => ?_)
  by_cases hq : q = i
  · subst hq
    exfalso
    apply hist j (by omega) call.start.origin.entered
    unfold ProcessDescriptors.Rebinds
    have n28 : (traceWith e sig b j).cpu.GPR[0].toNat = 28 := by
      change (regRax (traceWith e sig b j).cpu).toNat = 28
      rw [nr]; rfl
    rw [n28]
    trivial
  · exact others q f hq

def VisitTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Dup2Tick w e sig k a c o ∧ OrdinaryCall w e sig k a c o

def VisitStop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip : Addr) : Resume.Post :=
  fun l d => ∃ r, RunGuardCold.Altered.Pick w e sig b j n i ip r 1 l d ∧
    Assembly.Slice.UserResources w d ∧
    Frame (Dup2Keep i) (traceWith e sig b j).cpu.external d.cpu.external

theorem afterDispatch (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l c) (len : j+1+1 ≤ l)
    (sel : SlotModel.Selected w e i c) (kp : Kept a c) (dk : DataKept a c)
    (fresh : Fresh i (view a) y) (hd : SysTransition.Handler y 28 0x200cae x)
    (mt : Matches x (view c)) (nr : regRax (traceWith e sig b j).cpu = 28) :
    ∃ cost, Resume.PlanCost e sig (VisitTick w e sig) cost l c (VisitStop w e sig b j n i ip) := by
  have rt : RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
  have rtc : RuntimeTables w (view c).ram := tablesAtDup2 fresh hd mt rt sel.ready
  have cert := handlerLeaf ent.origin fresh hd mt rtc
  have plan := ProcessRings.Release.follow (i := l) (sig := sig)
    (Widen.input fun _ hp => FsRecovery.Close.ReleaseP.input hp) (kernelHandler call.env)
    sel.ready sel.kernel cert (.refl _)
  let U := UseSet (view c) i rtc.files
  refine ⟨_,(plan.history.map (Q := VisitTick w e sig) fun _ _ _ _ _ s =>
    ⟨.inr (.inr ⟨U,Leaf.original s.1⟩),.inr ⟨ReleaseP U,s⟩⟩).weaken ?_⟩
  rintro m d ⟨wide,_,rd,kd,kp2,dk2,_,t,⟨z,ex,atS,ram⟩,mt'⟩
  have body := wide.map (Q := Kernel.Proofs.Registry.PC.Avoid.Step (ReleaseP U) w e sig)
    fun _ _ _ _ _ h => Leaf.original h.1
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
  have steps := full.map (Q := KernelChecked w e sig) fun _ _ _ _ _ h => h.kernel
  have pt : Frame BootPT.area a.cpu.external d.cpu.external := fun q hq =>
    ((Dup2Keep.tables kept) q hq).trans (ent.frame q (Direct.Inputs.tables hq)).symm
  have init := ent.selected
  have seld : SlotModel.Selected w e i d :=
    ⟨rd,kd,init.system.transfer keep.regs,rd.image init.image pt,keep.root.trans init.root,
      KernelChecked.memory steps init.ready rd keep init.memory,
      by rw [data.debugctl]; exact init.off⟩
  have sa : ScheduledAnswer w e (traceWith e sig b) j i z.regs[0] d :=
    ⟨seld,data.ordinary ent.data,ans⟩
  have rtd : RuntimeTables w d.cpu.external := by
    have rt' : RuntimeTables w t.ram := by
      rw [ram]
      exact FsRecovery.SysClose.returned_tables ex.runtime i _
    exact rt'.frame (mt'.mem.mono fun _ hp => Records.input hp)
  have channels := dup2VisitChannels src call pre hist body ex (replyFiles ram mt') rtd
  have fixL := dup2Fixed src call pre hist body ex (replyFiles ram mt') rtd nr
  have hw := init.ready.world
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have fin := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have resources : Assembly.Slice.UserResources w d :=
    res.keep rtd fin (kept.mono fun _ hp => resource_dup2Keep hp)
  refine ⟨z.regs[0],⟨p,src,chk,call,⟨⟨k,a,pre,ent,full⟩,
    Nat.le_trans len (FaultDispatch.RolesCut.span_le body),sa,
    (sa.state i).trans ent.origin.runnable,
    (SysTransition.same_current (Dup2Keep.guards kept)).trans ent.origin.current,
    channels,rtd,?_,Dup2Keep.peers kept src.peers,fixL⟩⟩,resources,kept⟩
  intro q hq
  exact ((Dup2Keep.driver kept) q hq).trans (call.call.frame q hq.input).symm

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
