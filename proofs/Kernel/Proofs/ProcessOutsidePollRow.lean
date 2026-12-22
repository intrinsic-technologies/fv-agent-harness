import Kernel.Proofs.ProcessOutsidePollFresh
import Kernel.Proofs.ProcessOutsideFileTick
import Kernel.Proofs.ProcessOutVectorFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {j k l n t : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem retryReply (wide : WideReply) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (rp : RepliedW w e sig b j i ip l (traceWith e sig b l))
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu))
    (long : j+1+1 ≤ l) (le : l ≤ t) (before : Between (traceWith e sig b) (j+1) l) :
    Cut w e sig b j i t := by
  by_cases bl : (view (traceWith e sig b l)).regs[0] = KernelObjects.Dispatch.kBlock
  · have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
    exact Park.cut (rp.blocked ent.here ent.src chk call (cost := 1) (by decide) long eligible bl)
      long le before
  exact wide ent call rp bl long le before

namespace ScheduleProof.Poll
open RunGuardCold.Fresh.VisitPoll (HandlerStart)

theorem prepareAtRate (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (hw : valid w) (nz : Direct.NanoTime.mhz h.cpu.external ≠ 0) (hm : restricted w h.cpu.external)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (kp : SlotModel.Kept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 30 0x200cae x) (mt : Matches x (view h)) :
    HandlerStart w e i h := by
  have fr : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw mid.1 mid.2 steps
  have boot : Frame BootPT.area a.cpu.external h.cpu.external :=
    fr.mono fun _ hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have image := rd.image ent.selected.image boot
  have rt := res.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rt.fields (fr.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have memory := SlotModel.KernelChecked.memory steps ent.selected.ready rd kp ent.selected.memory
  refine ⟨pollEntry fresh hd mt,SlotModel.HighCert.Ready.ofImage rd image dma,kc,hm,?_,
    memory.trap,nz,io.data,image.slots i,io.slots i,rth⟩
  rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot]

end ScheduleProof.Poll

theorem pollRow (enter : Enter) (wide : WideReply) : Row (fun r => r = 30) := by
  intro w e sig b j i n ip t ent call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 30 at nr
  rcases enter ent call nr (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  have cv := cov.mono (Nat.le_of_lt hl)
  have nz := (ProcessBoundary.family.work.physical.cut ent.here.boot cv
    ⟨j,Nat.le_of_lt jl,ent.src.user.cpu.ready.slot.user.cpl⟩).2.1.1.1.calibrated.nonzero
  have start := ScheduleProof.Poll.prepareAtRate ent.src call rd.world nz hm pre src hist rd kc kp
    fresh hd mt
  obtain ⟨_,plan⟩ := ScheduleProof.Poll.freshBody (sig := sig) (l := l) b call.env rd.world start
  rcases toPoint rfl cv (Nat.le_of_lt hl) plan.history.toPrefix
      (Preserves.of_step fun _ hit => metadata (hit.2.2.1.mono fun _ hp => .inl (.inl hp))) with
    done | ⟨r,lo,hi,after,path,_,stage⟩
  · exact .inl (before.trans done)
  have rp := VisitPoll.replyOf ent.src call pre src hist rd kc kp dk fresh hd mt
    (path.map (fun _ _ _ _ _ hit => hit.1)) stage
  have ne : l ≠ r := by
    intro eq
    have first := start.args.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  have raw : regRax (traceWith e sig b j).cpu = 30 := BitVec.eq_of_toNat_eq nr
  exact retryReply wide ent call rp (by rw [raw]; unfold Assembly.Slice.RetryNumber; decide)
    (by omega) (Nat.le_of_lt hi) (before.trans after)

end Kernel.Proofs.Direct.ProcessOutside
