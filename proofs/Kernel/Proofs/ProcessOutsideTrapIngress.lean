import Kernel.Proofs.ProcessOutsideTrapLeaf
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutExecRelease
import Kernel.Proofs.UserFaultLeafGuard
import Kernel.Proofs.RunGuardPhysicalTrapHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fault
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open RunGuardCold
open SlotModel.SysSeek (ReadByte)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {i : Fin 16}

theorem original
    (h : Kernel.Proofs.OutsideTrap.Kernel.Proofs.Direct.RunGuardCold.TrapLeafTick w e sig k a c o) :
    TrapLeafTick w e sig k a c o ∧ Frame ReadByte a.cpu.external c.cpu.external := by
  rcases h with land | disp
  · exact ⟨.inl ⟨land.1,land.2.1.mono (fun _ hp => old hp),land.2.2⟩,
      land.2.1.mono fun _ hp => .inr (.inr hp)⟩
  obtain ⟨⟨⟨⟨⟨step,safe,fr⟩,ctrl⟩,mx⟩,rx⟩,skip⟩ := disp
  have sub : ∀ p, Registry.PC.FaultLeaf.DispatchKeep p →
      Kernel.Proofs.OutsideTrap.Kernel.Proofs.Registry.PC.FaultLeaf.DispatchKeep p := by
    rintro p (main | ist)
    · exact .inl (old main)
    exact .inr ist
  exact ⟨.inr ⟨⟨⟨⟨⟨step,safe,fr.mono sub⟩,ctrl⟩,mx⟩,
    rx.1,rx.2.imp_right (fun stores => stores.mono sub)⟩,skip⟩,
    fr.mono fun _ hp => .inl (.inr (.inr hp))⟩

theorem ingress (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (land : UserRun.AtTrap w sig (k+1) i (traceWith e sig b (k+1))) :
    ∃ (v : Int) (hv : Hardware v),
      Resume.PlanCost e sig (WithUpdate (CheckedTick w e sig b)) (SlotModel.FaultDispatch.cost v hv)
        (k+1) (traceWith e sig b (k+1)) (fun l d =>
          TrapExit w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) i v hv l d ∧
          TrapFiles w e sig k (traceWith e sig b (k+1)) l d ∧ FsRun.RuntimeTables w d.cpu.external) := by
  obtain ⟨v,hv,_,plan⟩ :=
    Kernel.Proofs.OutsideTrap.Kernel.Proofs.Direct.RunGuardCold.registeredTrapLeaf
      ent.here ent.src ent.tr land
  refine ⟨v,hv,?_⟩
  apply (plan.history.map (Q := WithUpdate (CheckedTick w e sig b)) fun _ _ _ _ edge s =>
    ⟨(trapLeafFacts.check (b := b) ent.here.boot.1 edge (original s).1).1.1.1,
      metadata ((original s).2.mono fun _ hp => .inl (.inl hp))⟩).weaken
  rintro l d ⟨path,_,exit,j,c,landing,dispatch⟩
  refine ⟨exit,⟨j,c,landing.map fun _ _ _ _ _ h =>
      Kernel.Proofs.OutsideTrap.Kernel.Proofs.Direct.RunGuardCold.landFiles h,
    dispatch.map fun _ _ _ _ _ h =>
      Kernel.Proofs.OutsideTrap.Kernel.Proofs.Direct.RunGuardCold.dispatchFiles h⟩,?_⟩
  have tab := ent.src.resources.tables.frame (Assembly.userRecords ent.log)
  have fr := path.fold (fun _ z => Frame FsRun.TableBytes
    (traceWith e sig b (k+1)).cpu.external z.cpu.external) (.refl _)
    fun _ _ _ _ prev _ h => prev.trans ((original h).2.mono fun _ hp => .inl hp)
  refine tab.fields fr fun q lo hi _ => exit.proc.selected.ready.present q ?_
  exact FsRun.Records.input ⟨by omega,by omega⟩

end Kernel.Proofs.Direct.ProcessOutside.Fault
