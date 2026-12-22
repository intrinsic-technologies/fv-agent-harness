import Kernel.Proofs.VisitFcntlKeep
import Kernel.Proofs.ProcessFileRegularReply
import Kernel.Proofs.ProcessSwitchStat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet.VisitBody
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records Channels Owners)
open Kernel.Proofs.Direct.ProcessRun (RoleStep Roles)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep Fresh AtDispatchEntry
  AnswerWords GuardBytes ScheduledAnswer)
open Kernel.Proofs.Direct.Assembly.Slice (LaterUser UserResources PeerState)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen OrdinaryCall RowLeaf ProtectsRows)
open Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow (Answered)
open Direct.Schedule (procTF_nat)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}

open Direct.ProcessFiles.Regular (ReplyFrame)
open Direct.FsRun (Balanced)

private theorem regularBody {b a c1 : PlatformState} {j k l1 n : Nat} {ip : Addr} {x y : View}
    {P : Ram → Prop} (save : ReplyFrame P)
    (transfer : ∀ {p : Fin 16} {u : View} {v act}, Balanced u.ram →
      Updates u p 0x200cae v act → P u.ram → P v)
    (old : P (traceWith e sig b j).cpu.external)
    (call : IssuedCall w e sig b j i n ip)
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l1 c1)
    (sel : SlotModel.Selected w e i c1) (kp : Kept a c1) (dk : DataKept a c1)
    (fresh : Fresh i (view a) y) (h : SysTransition.Handler y 29 0x200cae x)
    (mt1 : Matches x (view c1)) (nr : regRax (traceWith e sig b j).cpu = 29) :
    ∃ m, Resume.PlanCost e sig (OrdinaryCall w e sig) m l1 c1 (fun l d =>
      Answered w e sig b j i ip l d ∧
        P d.cpu.external) := by
  have he := call.env
  have o := ent.origin
  have rd1 := sel.ready
  have kc1 := sel.kernel
  have rt : RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => Records.input hp)
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesA,chA⟩ := call.pidRegistry pre ch
  have leP := FaultDispatch.RolesCut.span_le pre
  have leH := FaultDispatch.RolesCut.span_le hist
  have user := src.user.cpu.ready.slot.user.cpl
  obtain ⟨roles1,ch1⟩ := channelsHist hist ent.state ent.covered ⟨j,by omega,user⟩ rolesA chA
  obtain ⟨cov1,eq1,_⟩ := hist.traced ent.state ent.covered
  have rt1 := tablesAt fresh h mt1 rt rd1
  have pc1 : (view c1).pc = 0x202ec0 := mt1.pc.trans h.pc
  have entry : Caller (view c1) i 0x200cae :=
    (Fcntl.caller fresh.toCaller (by rw [fresh.spAt,Stack]; decide) h).actual mt1
  have planB := (Kernel.Proofs.Registry.PC.Avoid.followOther (sig := sig) (i := l1)
    (Widen.input fun _ hp => History.ProtectedByte.input hp) (kernelHandler he) rd1 kc1
    (VisitLeaf.sys_fcntl pc1 entry) (.refl _)).history
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable
    (planB.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ t => .inr (RowLeaf.fixed (P := History.ProtectedByte) t))
    (S := fun l d => Answered w e sig b j i ip l d ∧
      P d.cpu.external) (by
    rintro l2 c2 ⟨spanB,loB,rd2,kc2,kept2,data2,_,z,post,rel⟩
    have sched : Scheduled (view c1) i 0x200cae (view c2) := post.actual rel
    have obsB := spanB.map (Q := History.Observed w e sig)
      fun _ _ _ _ _ s => observed (NetRun.DenialVisit.Leaf.original s)
    obtain ⟨pathB,roles2,ch2⟩ := History.span_result eq1 cov1 obsB (by omega) ⟨j,by omega,user⟩
      roles1 ch1 rt1 sched.toUpdates
    obtain ⟨cov2,eq2,_⟩ := spanB.traced eq1 cov1
    obtain ⟨rep,top⟩ := replyAt sched fresh h mt1
    have value : (view c2).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
      rw [sched.result]
      exact Sys.action_ne (view c1) i
    have planC := (Kernel.Proofs.Registry.PC.Avoid.followOther (sig := sig) (i := l2)
      (Widen.input SysTransition.History.protectedInput) (kernelHandler he) rd2 kc2
      (VisitLeaf.replyLeaf rep top (readyAt o fresh h mt1 sched) value) (.refl _)).history
    refine ⟨14,(planC.map (Q := OrdinaryCall w e sig)
      fun _ _ _ _ _ t => .inr (RowLeaf.fixed (P := SysTransition.History.Protected) t)).weaken ?_⟩
    rintro l3 c3 ⟨spanC,loC,rd3,kc3,kept3,data3,_,t,⟨atS,tram⟩,mt3⟩
    obtain ⟨_,ch3⟩ := channelsH (spanC.map (Q := Kernel.Proofs.Registry.PC.Avoid.Step HP w e sig)
      fun _ _ _ _ _ s => NetRun.DenialVisit.Leaf.original s) eq2 cov2 ⟨j,by omega,user⟩ roles2 ch2
    have keep : Kept a c3 := kp.trans (kept2.trans kept3)
    have data : DataKept a c3 := dk.trans (data2.trans data3)
    have tablesC : RuntimeTables w c3.cpu.external := by
      have rtT : RuntimeTables w t.ram := by
        rw [tram]
        exact FsRecovery.SysClose.returned_tables (sched.runtime rt1) i _
      exact rtT.frame (mt3.mem.mono fun _ hp => Records.input hp)
    have frD : Frame (Outside i) (view a).ram (view c3).ram := by
      have last : Frame (Outside i) (view c2).ram t.ram := by
        rw [tram]
        exact afterStore _ _
      exact ((toEntry fresh h mt1).mono fun _ hp => ⟨hp.1,hp.2.1⟩).trans
        ((afterHandler sched).trans (last.trans (mt3.mem.mono fun _ hp => hp.1)))
    have frK : Frame (Outside i) (traceWith e sig b j).cpu.external c3.cpu.external :=
      (ent.frame.mono fun _ hq => hq.1).trans frD
    have ans : SysTransition.AnswerAt (traceWith e sig b) j i (view a) (view c2).regs[0]
        (view c3) := by
      have words : AnswerWords i (view a) (view c2).regs[0] t.ram := by
        rw [tram]
        exact wordsAt fresh h mt1 sched
      have guards : Frame GuardBytes (view a).ram t.ram := by
        rw [tram]
        exact guardsAt fresh h mt1 sched
      exact ⟨⟨mt3.pc.trans atS.pc,by rw [mt3.regs,atS.sp],by rw [mt3.regs,atS.tf],
        (mt3.mem.load (by direct_bounds)).trans atS.ret⟩,words.transfer mt3.mem,
        o.guards.trans (guards.trans (mt3.mem.mono fun _ hp => hp.input))⟩
    have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a l3 c3 :=
      (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
        ((spanB.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s.1 Widen.roles).trans
          (spanC.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s.1 Widen.roles))
    have pathK : Span e sig (KernelChecked w e sig) k a l3 c3 :=
      body.map fun _ _ _ _ _ s => s.kernel
    have pageTables : Frame BootPT.area a.cpu.external c3.cpu.external :=
      frD.mono fun _ hq => Outside.tables hq
    have sel3 : SlotModel.Selected w e i c3 :=
      ⟨rd3,kc3,ent.selected.system.transfer keep.regs,rd3.image ent.selected.image pageTables,
        keep.root.trans ent.selected.root,
        KernelChecked.memory pathK ent.selected.ready rd3 keep ent.selected.memory,
        by rw [data.debugctl]; exact ent.selected.off⟩
    have sa : ScheduledAnswer w e (traceWith e sig b) j i (view c2).regs[0] c3 := by
      refine ⟨sel3,data.ordinary ent.data,ans.toAtSchedule,?_,ans.guards⟩
      intro q hq
      have word := ans.words q hq
      rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from ent.regs] at word
      exact word
    have peers : PeerState i c3 := by
      have hp := src.peers
      refine hp.transfer ((Outside.owner frK).trans hp.owned) ((Outside.modeWord frK).trans hp.mode)
        ?_ (fun u ne => Outside.peerFrame frK u ne)
      refine ⟨(Outside.controlWord frK i 728 (.inl rfl)).trans hp.active.root,?_,
        hp.active.fx.frame (Outside.image frK i)⟩
      rw [Outside.controlWord frK i 736 (.inr rfl)]
      exact hp.active.fsLow
    have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external
        c3.cpu.external := by
      intro q hq
      exact (frK q (Outside.driver hq)).trans (call.call.frame q hq.input).symm
    have res : UserResources w c3 := by
      have hw := ent.selected.ready.world
      have r0 := src.resources
      have start := BootLayout.resourceIssued r0.io r0.dma call
      have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
      have fin := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 pathK
      have fr : Frame Sys.ProcField (traceWith e sig b j).cpu.external c3.cpu.external :=
        frK.mono fun _ hq => Outside.procField hq
      exact r0.keep tablesC fin (Sys.resourceFrame (frK.mono fun _ hq => Outside.root hq) fr)
    have leB := FaultDispatch.RolesCut.span_le spanB
    have leC := FaultDispatch.RolesCut.span_le spanC
    have fixL : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l3 := by
      have fix0 := ProcessDescriptors.Fixed.pidRegistry call (.zero _ _) src.user.system.fixed
      have seen0 : ∃ u ≤ j+1, (traceWith e sig b u).cpu.CPL = 3 :=
        ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
      have fixedPre : Span e sig RunGuardCold.AnswerChannels.Fixed (j+1) (traceWith e sig b (j+1)) k a :=
        pre.map fun _ _ _ _ _ s => ⟨.inl s.roleFrame,s.skip,s.files⟩
      have fixedHist : Span e sig RunGuardCold.AnswerChannels.Fixed k a l1 c1 :=
        hist.map fun _ _ _ _ _ s => ⟨.inl (s.request.guards.mono fun _ hp => .inr hp),s.skip,s.files⟩
      have before := fixedPre.trans fixedHist
      have spanA := (BlockFrame.KernelSpan.span rfl call.covered pre
        (fun hit => (hit.tick b).kernel)).trans
        (BlockFrame.KernelSpan.span ent.state ent.covered hist (fun hit => hit.request.kernel.priv.1))
      have spanMid := BlockFrame.KernelSpan.span eq1 cov1 spanB (fun hit => hit.1.1.kernel.priv.1)
      have spanEnd := BlockFrame.KernelSpan.span eq2 cov2 spanC (fun hit => hit.1.1.kernel.priv.1)
      have caller := BlockFrame.Mutator.issue (show j < l2 by omega) call.start.origin.entered (by
        change (regRax (traceWith e sig b j).cpu).toNat ∈ _
        rw [nr]
        decide) (spanA.trans spanMid)
      have fix1 := fix0.passSpan seen0 rfl call.covered spanA.inside
        (RunGuardCold.AnswerChannels.Fixed.pass (U := FsRecovery.Close.UsedAt c1.cpu.external) before)
        (Kernel.Proofs.Direct.FsRun.SameChannels.of_files (RunGuardCold.AnswerChannels.Fixed.files before))
      have upd := sched.toUpdates
      have frB := afterHandler sched
      have n29 : (traceWith e sig b j).cpu.GPR[0].toNat = 29 := by
        change (regRax (traceWith e sig b j).cpu).toNat = 29
        rw [nr]; rfl
      have fix2 : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l2 := by
        refine fix1.rebound (w := w) ⟨j,by omega,user⟩ (by omega) spanMid.inside caller (fun _ boot => pathB.keeps boot)
          (fun f => ⟨j,by omega,call.start.origin.entered,by
            unfold ProcessDescriptors.Rebinds; rw [n29]; trivial⟩) ?_ ?_ ?_ ?_ ?_ ?_
        · intro q f hq
          rw [eq1,eq2]
          exact Outside.fdWord frB q f hq
        · intro o
          rw [eq1,eq2]
          exact upd.readField o 4 (by omega) (by omega)
        · intro o
          rw [eq1,eq2]
          exact upd.readField o 8 (by omega) (by omega)
        · rw [eq2]
          exact sched.runtime rt1
        · have copy := fix1.copy
          rw [eq1] at copy
          rw [eq2]
          refine ProcessFiles.Copyable.fcntl (x := view c1) (r := (view c2).ram) copy upd ?_
          intro o
          exact upd.readField o 4 (by decide) (by decide)
        · have safe := fix1.service
          rw [eq1] at safe
          rw [eq2]
          refine ServiceNoFile.Safe.fcntl (x := view c1) (r := (view c2).ram) safe upd ?_
          intro o
          exact upd.readField o 4 (by decide) (by decide)
      have fixedC : Span e sig RunGuardCold.AnswerChannels.Fixed l2 c2 l3 c3 :=
        spanC.map fun _ _ _ _ _ s => ⟨.inl (s.1.1.frame.mono Widen.roles),s.1.2,
          s.1.1.frame.mono fun _ hp => .inl (.inr hp)⟩
      exact fix2.passSpan ⟨j,by omega,user⟩ eq2 cov2 spanEnd.inside
        (RunGuardCold.AnswerChannels.Fixed.pass (U := FsRecovery.Close.UsedAt c3.cpu.external) fixedC)
        (Kernel.Proofs.Direct.FsRun.SameChannels.of_files (RunGuardCold.AnswerChannels.Fixed.files fixedC))
    have first : Frame (SysSeek.preserved i) (traceWith e sig b j).cpu.external c1.cpu.external := by
      intro q hp
      exact (toEntry fresh h mt1 q hp).trans (ent.frame q hp.1)
    have middle : P c2.cpu.external :=
      transfer (p := i) (u := view c1) (v := (view c2).ram)
        rt1.balanced sched.toUpdates (save first old)
    have last : Frame (SysSeek.preserved i) c2.cpu.external c3.cpu.external := by
      intro q hp
      have kept := mt3.mem q hp.1
      rw [tram] at kept
      exact kept.trans (SysSeek.storeFrame i (view c2).ram (view c2).regs[0] q hp.2)
    exact ⟨⟨(view c2).regs[0],⟨⟨k,a,pre,ent,body⟩,by omega,sa,(sa.state i).trans o.runnable,
        (SysTransition.same_current sa.answer.guards).trans o.current,⟨owner,ch3⟩,tablesC,
        driver,peers,fixL⟩,
      res,sa.answer.guards.mono fun _ hp => .inr hp,fun v ne => Outside.held frK v ne⟩,
      save last middle⟩)
  exact ⟨_,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet.VisitBody

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.Fcntl (Updates)
open SlotModel.FsRun.Fcntl.Quiet.VisitBody (regularBody)
open SlotModel.FsRun.FamilyFiles.FstatVisit (ordinaryCpu)
open NetRun.DenialVisit (OrdinaryCall)
open NetRun.DenialVisit.FcntlRow (Answered)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem fcntlSaved {P : Ram → Prop} (save : ReplyFrame P)
    (transfer : ∀ {p : Fin 16} {u : View} {v act}, FsRun.Balanced u.ram →
      Updates u p 0x200cae v act → P u.ram → P v)
    (answer : AfterAnswer P) : CallRow P (fun nr => nr = 29) := by
  intro w e sig b j i n ip l entry call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 29 := BitVec.eq_of_toNat_eq num
  have visit := ProcessSwitch.handlerEntry entry
  obtain ⟨_,_,first⟩ := SlotModel.VisitDescriptor.descPrefix call (.inr (.inr nr))
  obtain ⟨_,path⟩ := RunGuardCold.Cost.bindVariable
    (first.map (Q := OrdinaryCall w e sig) fun _ _ _ _ _ hit => .inl hit)
    (S := fun t d => Answered w e sig b j i ip t d ∧ P d.cpu.external) (by
      rintro t c ⟨k,a,pre,_,ent,hist,_,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
      have hd29 : SlotModel.SysTransition.Handler y 29 0x200cae x := by
        rw [nr] at hd
        exact hd
      exact regularBody save transfer old call visit.src pre ent hist sel kp dk fresh hd29 mt nr)
  obtain ⟨t,d,lo,hi,_,_,⟨r,post,res,_⟩,kept⟩ :=
    ProcessSwitch.byUser path (fun s => (ordinaryCpu entry.here.boot.1 s).priv)
      rfl entry.here.covered next.order next.user
  have chk := (visit.log.user visit.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨visit.here,visit.src,chk,call,post⟩
  exact answer entry (pk.ready (by decide) res) cov next (by omega) hi kept

end Kernel.Proofs.Direct.ProcessFiles.Regular
