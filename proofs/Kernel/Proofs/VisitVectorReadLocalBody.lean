import Kernel.Proofs.VisitWriteFreshLocalAnswer
import Kernel.Proofs.VisitVectorReadEntry
import Kernel.Proofs.VisitReadFreshAccess
import Kernel.Proofs.VisitWriteFreshBlock
import Kernel.Proofs.AssemblyVisitUses
import Kernel.Proofs.FamilyVectorIOFreshRead
import Kernel.Proofs.FamilyVectorIOReadParkServiceAccess

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem filterUntouched (p : Addr) (hp : Window 0x62a9c0 22 p) :
    SlotModel.VectorIO.Untouched 0x123fda0 p := by
  have inp := ReapStable.input (.inl hp)
  unfold Window at hp
  exact ⟨inp,.inl (show p.toNat + 96 < 0x123fda0 by omega),by omega,
    fun win => by unfold Window at win; omega,.inr (by omega)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem readvRepliedLocal (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 2) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b)
      cost (j+1) (traceWith e sig b (j+1))
      (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183) fun o => routedReadv o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun l c => Replied w e sig b j i ip l c ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
      rintro l h ⟨span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
      have hd2 : SlotModel.SysTransition.Handler y 2 0x200cae x := by
        rw [nr] at hd
        exact hd
      obtain ⟨ready,seg,caller,env,fs,pool,_,code⟩ :=
        readvFreshEntry call entry.src pre ent hist rd kc fresh hd2 mt
      obtain ⟨nb,_,path⟩ := SlotModel.VectorIO.readvTrapPlanS0 (C := i ≠ 0) (sig := sig)
        (j := l) call.env caller env id ready seg fs pool code
      have actual := VisitRead.bodyPlan0 entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd2 mt
        path SlotModel.SysTransition.slotStores_dma
        (SlotModel.SysTransition.slotStores_nic entry.here.boot.1)
      refine ⟨nb,actual.weaken ?_⟩
      rintro l2 c ⟨body,secure,mx,res,kc2⟩
      have filter := (VisitWrite.dispatchFilter ent fresh hd2 mt).trans
        ((SlotModel.VectorIO.readvKeptFrame res).mono filterUntouched)
      exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd2 mt
        (readvEndAt kc body secure mx res kc2),filter⟩)
  refine ⟨c0+183+m,by omega,plan.history.weaken ?_⟩
  rintro _ _ ⟨_,lo,rp⟩
  exact ⟨lo,rp⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit
