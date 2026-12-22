import Kernel.Proofs.VisitTxSendPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant Widen)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i j n : Nat} {Q : View → Prop}

theorem LiveCall.followAt (cur : LiveCall w e sig b j i a)
    (sent : ∀ {k x y o}, Span e sig (RxLeaf w e sig) i a k x →
      Edge e sig k x y o → RxLeaf w e sig k x y o →
      LiveCall w e sig b j k x → SentAt w e sig b k ∧ RunIngress.ServiceAt e (steppedWith e sig b k))
    (handler : KernelHandler w e sig) (ready : Ready w e a) (state : KernelState a)
    (cert : Registry.PC.PhysicalJournal.Cert n (view a) Q) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a (fun k c =>
      LiveCall w e sig b j k c ∧
      Span e sig (RxLeaf w e sig) i a k c ∧ Span e sig (RxAnswerTick sig) i a k c ∧
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := Registry.PC.Avoid.followOther (i := i)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) handler ready state cert (.refl _)
  refine (plan.mapState
    (H := fun k c => LiveCall w e sig b j k c ∧ Span e sig (RxLeaf w e sig) i a k c)
    ⟨cur,.zero _ _⟩ ?_).weaken ?_
  · rintro k x y o edge s ⟨live,path⟩
    obtain ⟨frame,service⟩ := sent path edge s live
    obtain ⟨tick,next⟩ := live.leaf edge s frame service
    exact ⟨tick,next,path.snoc edge s⟩
  rintro k c ⟨⟨rd,kd,kp,dk,_,y,hy,mt⟩,live,path⟩
  exact ⟨live,path,path.map (fun _ _ _ _ edge s =>
    (RxTrack.ordinary cur.cut.boot.1 edge (rxLeafOrdinary s)).answer),rd,kd,kp,dk,y,hy,mt⟩

theorem LiveCall.followDevice (cur : LiveCall w e sig b j i a)
    (dev : Assembly.Device w e sig b i a) (reg : RunService.Registration e sig b i a)
    (handler : KernelHandler w e sig) (ready : Ready w e a) (state : KernelState a)
    (cert : Registry.PC.PhysicalJournal.Cert n (view a) Q) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a (fun k c =>
      LiveCall w e sig b j k c ∧
      Span e sig (RxLeaf w e sig) i a k c ∧ Span e sig (RxAnswerTick sig) i a k c ∧
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  refine cur.followAt ?_ handler ready state cert
  intro k x y o path edge s live
  have hb := cur.cut.boot
  have actual := live.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual live.cut.covered
  subst x y o
  have cpu := path.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ hit => (rxLeafProgress hb.1 hit).guarded
  have atK := dev.guardedInterval hb cur.cut.covered cpu reg
  have step := (rxLeafProgress hb.1 s).guarded
  obtain ⟨t,bus,_⟩ := retired_iff.mp edge
  exact ⟨live.cut.held.serviced hb atK.toScheduled atK.history atK.ready atK.debt edge step.nic,
    atK.history.service hb atK.toScheduled.raised atK.ready atK.debt bus (step.nic.bus bus)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
