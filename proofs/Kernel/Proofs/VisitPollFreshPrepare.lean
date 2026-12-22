import Kernel.Proofs.VisitPollFreshBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry PollTickX)
open SlotModel.Borrow.Poll (Stage PollExit pollJ freshBodyZeroX freshInvalidPlanX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

structure HandlerStart (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (h : PlatformState) : Prop where
  args : PollAt i (view h)
  ready : SlotModel.HighCert.Ready w e h
  kernel : SlotModel.KernelState h
  avail : restricted w h.cpu.external
  root : c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some i
  trap : UserRun.TrapBacked h.cpu.external
  rate : Direct.NanoTime.mhz h.cpu.external ≠ 0
  layout : Direct.UserMap.LayoutWords h.cpu.external
  pages : UserState.Tree h.cpu.external i
  slots : UserRun.SlotBacked h.cpu.external i
  tables : FsRun.RuntimeTables w h.cpu.external

theorem prepare (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (cut : AtCut VisitInvariant w e sig b j l h) (hm : restricted w h.cpu.external)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (kp : SlotModel.Kept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 30 0x200cae x) (mt : Matches x (view h)) :
    HandlerStart w e i h := by
  have hw := cut.boot.1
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
  have cal := (cut.extra ⟨j,cut.order,src.user.cpu.ready.slot.user.cpl⟩).calibrated
  refine ⟨pollEntry fresh hd mt,SlotModel.HighCert.Ready.ofImage rd image dma,kc,hm,?_,
    memory.trap,cal.nonzero,io.data,image.slots i,io.slots i,rth⟩
  rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot]

theorem serviceBody (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (s : HandlerStart w e 0 h) :
    ∃ m, Resume.PlanCost e sig (PollTickX w e sig base (pollJ 0)) m l h
      (Stage w e h (PollExit 0 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) := by
  by_cases big : 32 < (SlotModel.Borrow.Poll.count (Direct.HighCert.mask w (view h))).toNat
  · exact ⟨4,freshInvalidPlanX base he hw s.args s.ready (.inl s.kernel.segments)
      s.avail s.kernel.cs big⟩
  exact freshBodyZeroX base he hw s.args s.ready (.inl s.kernel.segments) s.avail s.kernel.cs
    (fun _ act => Option.some.inj (act.symm.trans s.root)) (by omega) s.rate s.layout s.pages
    s.slots s.tables.files s.tables.balanced s.tables.ends

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll
