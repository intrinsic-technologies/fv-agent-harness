import Kernel.Proofs.ProcessRingsPipeAlloc
import Kernel.Proofs.VisitDescriptorPipe2PhysicalRow
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.VisitStatPathLocal
import Kernel.Proofs.VisitDescriptorDispatch
import Kernel.Proofs.FsSyscallPipe2Strong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorQueue
open Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LocalRow PhysicalEntry VisitInvariant PhysicalTick
  transferHeld)
open Kernel.Proofs.Direct.SlotModel.VisitDescriptor (routedDesc)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h : PlatformState} {j l l2 : Nat} {i : Fin 16} {U : Fin 4 → Prop} {x : View}

theorem widePickGuarded {j n l cost : Nat} {ip r : Addr} {d : PlatformState}
    (p : WidePick w e sig b j n i ip r cost l d) :
    Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l d := by
  obtain ⟨_,_,pre,_,body,_⟩ := p.post.route
  exact (pre.map fun _ _ _ _ _ s => s.guarded p.entry.boot.1).trans
    (body.map fun _ _ _ _ _ s => (s.lite p.entry.boot.1).2.2.2)

theorem pipe2Queue :
    Kernel.Proofs.Direct.NetRun.DenialVisit.QueueRow (fun r _ _ _ => r = 27) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip entry0 call ok qsrc
  have entry := entry0.backedVisit.forgetBacking
  have nr : regRax (traceWith e sig b j).cpu = 27 := BitVec.eq_of_toNat_eq (by simpa using ok)
  have p := entry.here
  have src := entry.src
  have hb := p.boot
  have hw : valid w := hb.1
  have he := call.env
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨c0,plan1⟩ := VisitRead.entryPlan (cost := 183) entry call
    fun o => routedDesc o (.inl nr)
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable plan1.history
    (S := fun l d => Assembly.Slice.AnswerStop w e sig b j i l d ∧
      Kernel.Proofs.Direct.NetRun.DenialVisit.Transfer (traceWith e sig b) j l ∧
      RunGuardCold.ParkLocal (traceWith e sig b) l d ∧
      Kernel.Proofs.Direct.NetRun.DenialVisit.QueueCut e sig b l d) (by
    intro l h hR
    obtain ⟨span1,_,req,hm,k,a,pre,ent,hist,lok,rd,kc,kp,dk,x,y,fresh,hd0,mt⟩ := hR
    have hd : SlotModel.SysTransition.Handler y 27 0x200cae x := by
      rw [nr] at hd0
      exact hd0
    have cut := entry.cut span1
    have atH : traceWith e sig b l = h := cut.actual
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
    obtain ⟨dev,reg⟩ := VisitRead.handlerDevice entry call pre ent hist fresh hd0 mt
    have memH := SlotModel.KernelChecked.memory (hist.map fun _ _ _ _ _ s => s.1.kernel)
      ent.selected.ready rd kp ent.selected.memory
    have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
    obtain ⟨mb,planb⟩ := SlotModel.VisitDescriptor.Pipe2Physical.pipe2Body (U := Pipe2Used e sig b j) (b := b)
      (l := l) (sig := sig) ctx tabA hU
    have planT : Resume.PlanCost e sig (BodyTick (Pipe2Used e sig b j) w e sig b) (mb+14) l h
        (fun l3 d => (∃ r, WidePick w e sig b j n i ip r 1 l3 d ∧
          Assembly.Slice.UserResources w d) ∧ SlotModel.Ready w e d ∧
          Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external ∧
          ProcessRun.field d i ProcessRun.lm.procStateOff = 1 ∧
          Frame SlotModel.FsRun.FamilyFiles.VisitStatPath.FilterBytes h.cpu.external d.cpu.external) := by
      refine (planb.history.map (Q := BodyTick (Pipe2Used e sig b j) w e sig b)
        fun _ _ _ _ _ s => .inl s).bind ?_
      rintro l2 c ⟨body,lob,dW⟩
      have filterHC := SlotModel.FsRun.FamilyFiles.VisitStatPath.Span.filter
        (fun s => s.2.filter hw) body
      have d := doneOrig dW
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
      have path2 : Span e sig (RunGuardCold.Fresh.Pipe2Tick (Pipe2Used e sig b j) w e sig b) k a l2 c :=
        (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans
          (body.map fun _ _ _ _ _ s => s.1)
      have chan := pipe2ChannelsAt src call pre ent path2 hU' keepAC rtA (d.files rth) tab
      have rp := finishAtW src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan
        (pipe2FixedAt src call pre ent path2 hU' rtA (d.files rth) tab nr)
      have ans := answerPhysF (cost := 1) he p src chk call rp (by omega)
        (RunGuardCold.Fresh.Pipe2Rax.notBlock d.rax)
      refine (ans.map (Q := BodyTick (Pipe2Used e sig b j) w e sig b)
        fun _ _ _ _ _ s => .inr s).weaken ?_
      rintro l3 d3 ⟨⟨pick,res⟩,rd3,keep3,run3,filter3⟩
      exact ⟨⟨_,pick,res⟩,rd3,keep3,run3,filterHC.trans filter3⟩
    subst atH
    have cal := (cut.extra ⟨j,cut.order,src.user.cpu.ready.slot.user.cpl⟩).calibrated
    have phys := SlotModel.VisitDescriptor.Fresh.physLift (i := i) (j := j)
      (nr := (regRax (traceWith e sig b j).cpu).toNat) hb cut.covered dev reg cut.balance cal cut.held
      (kp.root.trans ent.selected.root) memH.trap req planT (fun s => BodyTick.phys s)
      (fun span hit => pipeAllocRows hw cut.covered (pipeAllocUsed tabA hU') span hit)
    refine ⟨_,phys.history.weaken ?_⟩
    rintro l3 d ⟨span,_,⟨r,pick,res⟩,rdD,keepJ,runD,filterHD⟩
    have whole := span1.trans span
    have toH : Frame SlotModel.FsRun.FamilyFiles.VisitStatPath.FilterBytes
        (traceWith e sig b j).cpu.external (traceWith e sig b l).cpu.external :=
      (ent.frame.mono fun _ hp => (SlotModel.FsRun.FamilyFiles.VisitStatPath.filterKeep hp).1).trans
        ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp =>
          SlotModel.FsRun.FamilyFiles.VisitStatPath.filterOutside i hp)
    have run : SlotModel.Schedule.stateWord d.cpu.external i = 1 :=
      (ProcessRun.field_load d i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec runD)
    refine ⟨⟨r,pick.ready (by decide) res⟩,transferHeld src (by rw [nr]; decide)
      (entry.cut whole).actual rdD.core.priv
      ((FreshKeepW.guards keepJ).mono fun _ hp => .inr hp) (fun _ ne => FreshKeepW.held keepJ ne),
      entry0.freshLocal whole rdD.core.priv run keepJ (toH.trans filterHD),
      Kernel.Proofs.Direct.NetRun.DenialVisit.QueueCut.fresh qsrc entry0 (widePickGuarded pick)
        (fun s => s.toQuietCpu) keepJ⟩)
  exact ⟨c0+183+m,by omega,total⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorQueue
