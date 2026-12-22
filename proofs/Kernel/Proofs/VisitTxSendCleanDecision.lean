import Kernel.Proofs.VisitTxSendCleanFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.EgressRun (Holds Decision Point Filtered decisionCost)
open Direct.NetRun (BudgetBytes)
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalTick PhysicalPlan)
open Direct.SlotModel.NetRun.Send (Caller)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d root : PlatformState} {i j k h p l n : Nat} {f : ByteArray}
  {x y : View} {Q : Resume.Post}

theorem budgetPhysical (cur : Idle w e sig b j p h i a) (bound : f.size ≤ 1514)
    (path : Resume.PlanCost e sig (Budget.Tick w e sig) n i a Q) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a
      (fun k c => Span e sig DmaRun.KernelData i a k c ∧ (Q k c ∧ Idle w e sig b j p h k c) ∧
        Span e sig (Holds f) i a k c ∧ Span e sig (RxAnswerTick sig) i a k c ∧
        (FlowCert.DmaBacked a.cpu.external → FlowCert.DmaBacked c.cpu.external)) := by
  let both : Check := fun k u v o =>
    PhysicalTick VisitInvariant w e sig b k u v o ∧ Budget.Tick w e sig k u v o ∧ Holds f k u v o
  have run : Resume.PlanCost e sig both n i a (fun k c => Q k c ∧ Idle w e sig b j p h k c) := by
    refine path.mapState cur ?_
    intro k u v o edge s old
    obtain ⟨tick,after⟩ := Budget.advance old edge s
    exact ⟨⟨tick,s,s.holds old.live.cut.boot.1 edge (old.marked.online old.up).2 bound⟩,after⟩
  apply (run.history.map (Q := PhysicalTick VisitInvariant w e sig b)
    (fun _ _ _ _ _ s => s.1)).weaken
  rintro k c ⟨span,_,post⟩
  refine ⟨span.map (fun _ _ _ _ _ s => cpuData (s.2.1.cpu cur.live.cut.boot.1)),
    post,span.map (fun _ _ _ _ _ s => s.2.2),span.map (fun _ _ _ _ _ s => s.2.1.answer),?_⟩
  intro backed
  exact span.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) backed
    fun _ _ _ _ old edge s => RunService.replay_aperture edge (s.2.1.cpu cur.live.cut.boot.1).log old

theorem decision (handler : KernelHandler w e sig)
    (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (cur : Idle w e sig b j p h l d)
    (pre : Verdict w e sig b i root (view a) f l d) :
    Plan w e sig b (Budget.Decided w e sig b j p h a i root f l d) l d := by
  obtain ⟨y,point,filter,caller⟩ := pre.out
  have now : Budget.Cursor w e sig b root y l d := ⟨point,pre.kernel,pre.data⟩
  have run := now.decision (s := 0x123fef0) handler filter.pc caller.sp ⟨by decide,by decide⟩
  have bound : f.size ≤ 1514 := src.len ▸ start.fit.2
  refine ⟨decisionCost y 0x123fef0,by unfold decisionCost; omega,(budgetPhysical cur bound run).weaken ?_⟩
  rintro k c ⟨hist,⟨⟨result,ready,kernel,kept,data⟩,idle⟩,held,answer,dma⟩
  have high : HighCert.Ready w e c := by
    refine ⟨ready,?_,dma pre.ready.aperture⟩
    rw [kept.root]
    exact start.result.result.1.root.frame kept.tables
  have keep : Frame Budget.Keep a.cpu.external d.cpu.external :=
    (start.frame.trans pre.frame).mono fun _ hp => hp.1
  exact ⟨hist,idle,high,kernel,kept,data,start.answer.trans (pre.answer.trans answer),
    keep.trans (Budget.decisionFrame point result),pre.held.trans held,pre.before,y,point,filter,caller,result⟩

theorem charge (start : Started w e sig b j a p h i root)
    (handler : KernelHandler w e sig)
    (src : Source (traceWith e sig b) j a root f)
    (cfg : EgressRun.Filter.Settings root.cpu.external (effectiveCfg pin w.deviceMac)) :
    Plan w e sig b (fun k c =>
      ∃ l first, Budget.Decided w e sig b j p h a i root f l first k c) i root := by
  refine (filterRun start handler src cfg).after ?_
  rintro l first ⟨idle,pre⟩
  exact (decision handler start src idle pre).weaken fun dec => ⟨l,first,dec⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
