import Kernel.Proofs.UserFaultLeafPlan
import Kernel.Proofs.NetRunPendingDenialFaultTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel
open SlotModel.TrapLanding.Protection (LeafLand)
open SlotModel.FaultDispatch (AtProc)
open Kernel.Proofs.Registry.PC.FaultLeaf (Keep DispatchKeep)
open UserFault (Hardware index)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {k l t : Nat} {i : Fin 16} {o : StepObs} {a c : PlatformState}

def TrapLeafTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => LeafLand w e sig t a c o ∨ Trap.MxOther DispatchKeep w e sig t a c o

theorem landFiles (h : LeafLand w e sig t a c o) : LandFiles w e sig t a c o :=
  ⟨h.1,h.2.1.mono fun _ hp => .inl (.inr hp)⟩

theorem dispatchFiles (h : Trap.MxOther DispatchKeep w e sig t a c o) :
    DispatchFiles w e sig t a c o :=
  ⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2.1,h.1.1.1.1.2.2.mono fun _ hp => .inl (.inl (.inl hp))⟩,
      h.1.1.1.2⟩,h.2⟩,h.1.1.1.1.2.2.mono fun _ hp => .inl (.inl (.inr hp))⟩

theorem registeredTrapLeaf (p : Here w e sig b (k+1) y)
    (src : LaterUser w e sig b k x i)
    (tr : UserRun.Transition w e sig b k x i y o)
    (land : UserRun.AtTrap w sig (k+1) i y) :
    ∃ (v : Int) (hv : Hardware v),
      0 < FaultDispatch.cost v hv ∧
      Resume.PlanCost e sig (TrapLeafTick w e sig) (FaultDispatch.cost v hv)
        (k+1) y (fun l d => TrapExit w e sig b k x y i v hv l d ∧
          ∃ j c, Span e sig (LeafLand w e sig) (k+1) y j c ∧
            Span e sig (Trap.MxOther DispatchKeep w e sig) j c l d) := by
  have atY := UserRun.at_prefix p
  have ctx := SlotModel.TrapLanding.Context.ofAt atY land.present land.precise
  have owner := FaultDispatch.trapOwner atY src.user tr land
  obtain ⟨dev,reg⟩ := src.user.system.device.transition p.boot tr src.registered
  obtain ⟨v,hv,stub⟩ := SlotModel.TrapLanding.leafUserPlan (sig := sig) (k := k+1)
    ctx land.trap land.saved
  refine ⟨v,hv,Nat.lt_of_lt_of_le (SlotModel.TrapLanding.cost_pos v) (Nat.le_add_right _ _),?_⟩
  apply (stub.history.map (Q := TrapLeafTick w e sig)
    (fun _ _ _ _ _ h => .inl h)).bind
      (m := FaultDispatch.steps (index v hv))
  rintro j c ⟨startF,stubTime,arr⟩
  have localCtx := FaultDispatch.arrival_context land.toLanding land.off arr
  have own := FaultDispatch.arrival_owner owner arr
  have body := localCtx.leafCall (k := j) (sig := sig) ctx.env own
    (FaultDispatch.arrival_call own hv arr)
  apply (body.history.map (Q := TrapLeafTick w e sig)
    (fun _ _ _ _ _ h => .inr h)).weaken
  rintro l d ⟨pathF,bodyTime,exit,_⟩
  have start := startF.map fun _ _ _ _ _ h => h.1.1
  have path := pathF.map fun _ _ _ _ _ h => (dispatchFiles h).1.1
  have atProc : AtProc w e sig k x y i v hv l d :=
    ⟨FaultDispatch.trapFrame atY tr,land,j,c,start,arr,
      path.map (fun _ _ _ _ _ h => h.1),exit⟩
  obtain ⟨cov,actual,_⟩ := atProc.kernel.traced p.atIndex p.covered
  obtain ⟨device,registered⟩ := dev.guarded p.boot p.covered
    (atProc.guarded.map fun _ _ _ _ _ h => trapService p.boot.1 h) atProc.driver reg
  exact ⟨⟨atProc,⟨j,c,start,stubTime,arr,path,bodyTime,exit⟩,cov,actual,device,registered⟩,
    j,c,startF,pathF⟩

end Kernel.Proofs.Direct.RunGuardCold
