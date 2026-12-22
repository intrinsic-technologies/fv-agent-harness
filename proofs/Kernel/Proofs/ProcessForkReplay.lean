import Kernel.Proofs.ProcessForkNoSlot
import Kernel.Proofs.ProcessForkSuccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p : Fin 16} {j n l : Nat} {ip : Addr}

theorem forkReceipt (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 22)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ForkReceipt w e sig b p ip j l := by
  have ax : regRax (traceWith e sig b j).cpu = 22 := BitVec.eq_of_toNat_eq nr
  obtain ⟨t,le,app,visit⟩ := atResult call.covered (forkVisitPlan ent call ax)
    (fun _ _ hit => hit.outcome.status) lt (.inl user)
  rcases visit with ⟨path,out | out | out⟩ | ⟨k,f,path,h,x,c,src,lo,mem,kd,dd,z,point,res⟩
  · exact forkRefusalReceipt ent call ax app le user path out (.inl rfl)
  · exact forkRefusalReceipt ent call ax app le user path out (.inr rfl)
  · exact forkNoSlotReceipt ent call ax app le user path out
  rcases res with ⟨ok,span,post⟩ | ⟨bad,span,post⟩
  · exact forkSuccessReceipt ent call ax app le user path src lo mem kd dd point ok span post
  · exact forkNoMemReceipt ent call ax app le user path src lo mem kd dd point bad span post

end Kernel.Proofs.Direct.ProcessFiles
