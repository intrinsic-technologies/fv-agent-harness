import Kernel.Proofs.VisitTxSendPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant Widen)
open Direct.EgressRun (InFlight)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k t p n : Nat} {f : ByteArray}
  {o : StepObs} {Q : View → Prop}

theorem LiveCall.flightLeaf (cur : LiveCall w e sig b j k a)
    (flight : InFlight w e sig b t p f k a) (edge : Edge e sig k a c o)
    (leaf : RxLeaf w e sig k a c o) :
    PhysicalTick VisitInvariant w e sig b k a c o ∧ LiveCall w e sig b j (k+1) c ∧
      InFlight w e sig b t p f (k+1) c := by
  have hb := cur.cut.boot
  have actual := cur.cut.actual
  obtain ⟨_,next,out⟩ := edge.actual actual cur.cut.covered
  subst a c o
  have cpu := (rxLeafProgress hb.1 leaf).guarded
  obtain ⟨post,_,auth,service⟩ := flight.edge hb edge cpu.priv cpu.empty cpu.cpu cpu.register
  have sent := sentOfSubmission flight.origin (auth (fun _ => False)) cpu.priv
    (emittedLe flight.phase) post.posted
  obtain ⟨tick,live⟩ := cur.leaf edge leaf sent service
  exact ⟨tick,live,post⟩

theorem LiveCall.followFlight (cur : LiveCall w e sig b j i a)
    (flight : InFlight w e sig b t p f i a)
    (handler : KernelHandler w e sig) (ready : Ready w e a) (state : KernelState a)
    (cert : Registry.PC.PhysicalJournal.Cert n (view a) Q) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a (fun k c =>
      LiveCall w e sig b j k c ∧ InFlight w e sig b t p f k c ∧
      Span e sig (RxLeaf w e sig) i a k c ∧ Span e sig (RxAnswerTick sig) i a k c ∧
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have plan := Registry.PC.Avoid.followOther (i := i)
    (Widen.input (fun _ hp => Registry.PC.Journal.kept_input hp)) handler ready state cert (.refl _)
  refine (plan.history.mapState
    (H := fun k c => LiveCall w e sig b j k c ∧ InFlight w e sig b t p f k c)
    ⟨cur,flight⟩ fun edge s old => old.1.flightLeaf old.2 edge s).weaken ?_
  rintro k c ⟨⟨path,_,rd,kd,kp,dk,_,y,hy,mt⟩,live,post⟩
  exact ⟨live,post,path,path.map (fun _ _ _ _ edge s =>
    (RxTrack.ordinary cur.cut.boot.1 edge (rxLeafOrdinary s)).answer),rd,kd,kp,dk,y,hy,mt⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
