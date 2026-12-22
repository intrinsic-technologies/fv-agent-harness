import Kernel.Proofs.ProcessSwitchStat
import Kernel.Proofs.FsSyscallOpenQueue
import Kernel.Proofs.NicAdminChdirQueue
import Kernel.Proofs.VisitDescriptorQueuePipe2

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open ProcessRun (field lm)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.VisitMkdir.Framed (routedFile)
open SlotModel.FsRun.SysOpen (openBodyQ OpenPhys)
open RunGuardCold.Fresh (FreshKeepW FreshKeepCwd finishAt finishAtCwd finishAtW)
open NetRun.DenialVisit (Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

theorem wideCut
    (entry : NetRun.DenialVisit.PhysicalEntry NetRun.DenialVisit.LiveQueueVisits w e sig b j i)
    (call : SlotModel.SysTransition.IssuedCall w e sig b j i n ip)
    (rp : RunGuardCold.Fresh.RepliedW w e sig b j i ip t c)
    (nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (atC : traceWith e sig b t = c) (cov : CoveredPrefix e sig b t)
    (jt : j+1+1 ≤ t) (tl : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := RunGuardCold.Fresh.DescriptorPhysical.answerPhysF call.env entry.here entry.src chk call rp jt nb
  obtain ⟨m,d,lo,upper,_,_,⟨pick,res⟩,_,fr,_⟩ := byUser ans
    (fun s => (Leaf.checked (b := b) entry.here.boot.1 s).2.priv) atC cov tl user
  exact scheduledCut call (pick.ready (by decide) res) pick.post.answer
    (fun _ ne => FreshKeepW.held fr ne) (by omega) upper

open SlotModel.FsRun.OpenQueue in
theorem openCut : RegularCut 4 := by
  intro w e sig b j i n ip l entry call nr lt user
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env (openDenied ent.origin nr cap)
    exact framedCut entry call (by omega) plan lt user
  have ev := handlerEntry entry
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (cost := 183)
    fun o => routedFile o nr (by decide) (by decide) Framed.Safe.routeOpen Framed.Safe.tail208354
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  rw [nr] at hd
  obtain ⟨_,_,plan⟩ := openBodyQ ev.src call pre ent hist fresh hd mt
    (allowedEntry ev.src ent fresh hd mt cap) rd kc hm nr
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,out,chan,fixed,nb,_⟩ :=
    byUser plan (fun s => (OpenPhys.check s).2.priv) atH cov ul user
  have rp := finishAtW ev.src call pre ent hist rd kp dk fresh hd mt out chan fixed
  exact wideCut entry call rp nb atC (path.traced atH cov).1 (by omega) tl user

open SlotModel.ChdirReplay in
theorem chdirCut : RegularCut 16 := by
  intro w e sig b j i n ip l entry call nr lt user
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (chdirClosedF ent.origin nr cap)
    exact framedCut entry call (by omega) plan lt user
  have ev := handlerEntry entry
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (cost := 183)
    fun o => routedFile o nr (by decide) (by decide) Framed.Safe.routeChdir Framed.Safe.tail2084ec
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  rw [nr] at hd
  obtain ⟨_,_,plan⟩ := SlotModel.FsRun.Paths.VisitChdir.chdirBodyF ev.src call pre ent hist fresh hd mt
    (allowedEntry ev.src ent fresh hd mt cap) rd kc hm
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,out,nb,_⟩ :=
    byUser plan (fun s => (SlotModel.FsRun.VisitChmod.RowStep.check s).2.priv) atH cov ul user
  have covC := (path.traced atH cov).1
  rcases out with en | en
  · have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt en
    exact nonblockingCut entry call rp nb atC covC (by omega) tl user
  have rp := finishAtCwd ev.src call pre ent hist rd kp dk fresh hd mt en
  have chk := (ev.log.user ev.src.user.cpu.ready.slot.user.cpl).1
  have ans := RunGuardCold.Fresh.VisitChdir.answerLeafFCwd call.env ev.here ev.src chk
    call rp (cost := 1) (by omega) nb
  obtain ⟨m,d,lo,upper,_,_,pick,res,fr,_⟩ := byUser ans
    (fun s => (Leaf.checked (b := b) ev.here.boot.1 s).2.priv) atC covC tl user
  exact scheduledCut call (pick.ready (by decide) res) pick.post.answer
    (fun _ ne => FreshKeepCwd.held fr ne) (by omega) upper

open RunGuardCold.Fresh
open SlotModel.VisitDescriptor (routedDesc)

theorem pipe2Cut : RegularCut 27 := by
  intro w e sig b j i n ip last original call nr lt user
  have entry := handlerEntry original
  have src := entry.src
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨_,plan1⟩ := VisitRead.entryPlan (cost := 183) entry call
    fun o => routedDesc o (.inl nr)
  obtain ⟨l,h,lo,hi,span1,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd0,mt⟩ :=
    byUser plan1 (fun s => s.priv) rfl entry.here.covered lt user
  have hd : SlotModel.SysTransition.Handler y 27 0x200cae x := by
    rw [nr] at hd0
    exact hd0
  have cut := entry.cut span1
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have bootAH : Frame BootPT.area a.cpu.external h.cpu.external :=
    frAH.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ctx : Pipe2Ctx w e i a h x := by
    refine ⟨hw,he,rd,kc,ioH,dmaH,ent.selected.image,bootAH,?_,
      hm,mt,hd.pc,sp,?_,
      (hd.keep 7 (by decide) (by decide)).trans fresh.proc⟩
    · intro zero v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    · have wd := hd.word
      rw [sp] at wd
      exact wd
  have tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    frAH.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have pipeJ (r : Nat) (small : r < 4) :
      ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) =
        ramReadU32 (traceWith e sig b j).cpu.external (Transport.pipeAddr FsRun.lm r) := by
    have area := FsRun.TableBytes.pipe ⟨r,by omega⟩
    exact LoaderSpan.word32 ent.frame _
      (fun t ht => FsRun.Records.input (FsRun.TableBytes.records (area.byte t (by omega))))
  have hU : ∀ r, Pipe2Used e sig b j r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r := by
    intro r hr
    unfold SlotModel.FsRecovery.Close.UsedAt
    rw [pipeJ r.val r.isLt]
    exact hr
  have hU' : ∀ r (small : r < 4), ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) = 1 →
      Pipe2Used e sig b j ⟨r,small⟩ := by
    intro r small hr
    unfold Pipe2Used SlotModel.FsRecovery.Close.UsedAt
    rw [← pipeJ r small]
    exact hr
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external := FsRun.TableBytes.channels tabA
  obtain ⟨mb,planb⟩ := SlotModel.VisitDescriptor.Pipe2Physical.pipe2Body (U := Pipe2Used e sig b j) (b := b)
    (l := l) (sig := sig) ctx tabA hU
  obtain ⟨t,c,mid,upper,body,atC,dW⟩ := byUser planb
    (fun s => (s.1.wide.lite hw).2.2.2.priv) atH cut.covered hi user
  have d := DescriptorPhysical.doneOrig dW
  have keepAC : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (d.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : FsRun.SameChannels a.cpu.external c.cpu.external ∨
      SlotModel.FsRun.Pipe2.Made i a.cpu.external c.cpu.external := by
    rcases d.tab with same | made
    · exact .inl (sameAH.trans same)
    · exact .inr (made.back tabA)
  have path2 : Span e sig (Pipe2Tick (Pipe2Used e sig b j) w e sig b) k a t c :=
    (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans
      (body.map fun _ _ _ _ _ s => s.1)
  have chan := pipe2ChannelsAt src call pre ent path2 hU' keepAC rtA (d.files rth) tab
  have rp := finishAtW src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan
    (pipe2FixedAt src call pre ent path2 hU' rtA (d.files rth) tab nr)
  exact wideCut original call rp (Pipe2Rax.notBlock d.rax) atC
    (body.traced atH cut.covered).1 (by omega) upper user

end Kernel.Proofs.Direct.ProcessSwitch
