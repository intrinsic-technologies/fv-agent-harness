import Kernel.Proofs.ServiceNoFileAllowed
import Kernel.Proofs.ProcessSwitchImagePathRoute
import Kernel.Proofs.AssemblyLiveReplay
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.FsSyscallOpenChannels

namespace Kernel.Proofs.Direct.ProcessSwitch.Path
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.SysOpen (ChanBytes OpenChan OpenKeep chanInputs chanResolve keepScratch
  openFrontP bodyPlanP)
open SlotModel.FsRun.FamilyFiles (Scratch allowedEntry)
open SlotModel.FsRun.VisitMkdir.Framed (routedFile)
open RunGuardCold.Fresh (EndAtW FreshKeepW finishAtW toEntry openChannelsAt openFixedAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.structureInstances false

private theorem channelFile (q : Addr) (hq : ChanBytes q) : Registry.fileBytes q := by
  rcases hq with ⟨md | fd | ⟨j,file⟩ | ⟨p,pipe⟩,outside⟩
  · exact (outside md).elim
  · exact .inl fd
  · unfold Window at file
    exact .inr ⟨by omega,by omega⟩
  · unfold Window at pipe
    exact .inr ⟨by omega,by omega⟩

variable [Kernel.Proofs.NetworkConfig]

open SlotModel.FsRun.OpenQueue in
theorem openAtStop {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n l : Nat} {i : Fin 16} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 4)
    (lt : j < l) (stop : Stop w e sig b i l) : OpenCut w e sig b i j l := by
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env (openDenied ent.origin nr cap)
    exact denied entry call (by omega) plan lt stop
  obtain ⟨_,head⟩ := front entry call (cost := 183)
    fun o => routedFile o nr (by decide) (by decide) Framed.Safe.routeOpen Framed.Safe.tail208354
  obtain ⟨u,h,lu,ul,span,atH,hm,k,a,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    beforeStop head (fun s => s) rfl entry.here.covered lt stop
  rw [nr] at hd
  have ae := allowedEntry entry.src ent fresh hd mt cap
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    entry.src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  obtain ⟨_,_,resolve⟩ := openFrontP entry.src call pre ent hist fresh hd mt ae rd kc hm
  have cov := (span.traced (b₀ := b) rfl entry.here.covered).1
  obtain ⟨t,c,ut,tl,first,atC,s1,hmc,hrd,kcc,res⟩ :=
    beforeStop resolve (fun s => .openFile s) atH cov ul stop
  have rtZ : FsRun.RuntimeTables w (view c).ram := rth.frame (res.frame.mono fun q hq =>
    ⟨FsRun.Records.input hq,fun s => by
      unfold FsRun.Records at hq
      unfold Scratch Window at s
      omega⟩)
  have uidZ : memLoad (view c).ram (ProcessRun.entryAddr i + 700) 32 ≠ 0 := by
    have e7 := ProcessRun.field_nat i (off := 700) (by decide)
    have hi := i.isLt
    have ld := res.frame.load (a := ProcessRun.fieldAddr i 700) (n := 32)
      ⟨by omega,by omega,fun q lo up => ⟨FsRun.Records.input (by unfold FsRun.Records; omega),
        fun s => by unfold Scratch Window at s; omega⟩⟩
    intro zero
    exact ae.uid (ld.symm.trans zero)
  obtain ⟨_,body⟩ := bodyPlanP (b := b) (k := t) (SlotModel.kernelHandler call.env) hrd kcc hmc
    ⟨rfl,rfl,rfl,Frame.refl _⟩ res ae.proc rtZ uidZ
  have covC := (first.traced atH cov).1
  obtain ⟨t2,c2,tt,tl2,second,atC2,s2,v,⟨done,_⟩,vm⟩ :=
    beforeStop body (fun s => .openFile s) atC covC tl stop
  have seg := s1.trans s2
  have keepHC : Frame (OpenKeep i) h.cpu.external c2.cpu.external :=
    (((res.frame.mono fun _ hq => keepScratch (p := i) hq :
      Frame (OpenKeep i) (view h).ram (view c).ram)).trans done.keep).trans
      (vm.mem.mono fun _ hq => hq.1)
  have rtC : FsRun.RuntimeTables w c2.cpu.external :=
    done.tables.frame (vm.mem.mono fun _ hq => FsRun.Records.input hq)
  have en : EndAtW w e sig b i u h t2 c2 :=
    ⟨seg.body.map fun _ _ _ _ _ s => .inl s,seg.ready,seg.kernel,seg.kept,seg.data,
      seg.backing,seg.tables,seg.memory,seg.prior,seg.mx,
      by rw [vm.pc]; exact done.pc,by rw [vm.regs]; exact done.sp,
      by rw [vm.regs]; exact done.bx,by rw [vm.regs]; exact done.r15,keepHC,fun _ => rtC⟩
  have keepAC : Frame (FreshKeepW i) a.cpu.external c2.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (keepHC.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : OpenChan i a.cpu.external c2.cpu.external :=
    (((done.chanOf.pre (res.frame.mono chanResolve)).pre (frAH.mono fun q hq =>
      ⟨chanInputs q hq,SlotModel.FsRecovery.SysClose.tables_outside hq.1 i⟩)).post
      (vm.mem.mono chanInputs))
  have path : Span e sig (RunGuardCold.Fresh.Tick w e sig b) k a t2 c2 :=
    (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s)).trans seg.body
  have rp := finishAtW entry.src call pre ent hist rd kp dk fresh hd mt en
    (openChannelsAt entry.src call pre ent path keepAC rtA rtC tab)
    (openFixedAt entry.src call pre ent path rtA rtC tab nr
      (ServiceNoFile.allowed entry.src ent fresh hd mt ae))
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := RunGuardCold.Fresh.DescriptorPhysical.answerPhysF call.env entry.here entry.src chk
    call rp (cost := 1) (by omega) (by rw [vm.regs]; exact done.value)
  obtain ⟨m,d,lo,upper,tail,_,reply,_,⟨pick,resources⟩,_,fr,_⟩ :=
    beforeStop ans.history (fun s => .answer s) atC2 (second.traced atC covC).1 tl2 stop
  have after : Frame ChanBytes c2.cpu.external d.cpu.external :=
    reply.fold (fun _ z => Frame ChanBytes c2.cpu.external z.cpu.external) (.refl _)
      fun _ _ _ _ prev _ hit => prev.trans (hit.1.1.frame.mono fun q hq =>
        .inl (.inl (.inr (channelFile q hq))))
  exact ⟨m,d,_,by omega,upper,pick.ready (by decide) resources,
    (tab.pre (ent.frame.mono chanInputs)).post after,
    ((span.trans first).trans second).trans tail,FreshKeepW.fx fr,fun _ ne => FreshKeepW.held fr ne⟩

theorem openFile : Route 4 := by
  intro w e sig b j i n ip l entry call nr lt stop
  exact (openAtStop entry call nr lt stop).cut

end Kernel.Proofs.Direct.ProcessSwitch.Path
