import Kernel.Proofs.ProcessSwitchRetryFp
import Kernel.Proofs.ProcessSwitchReplied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh (Replied)
open Assembly.Slice (RetryNumber)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant PhysicalTick)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {l j n cost : Nat} {i : Fin 16} {ip : Addr}

theorem repliedFp (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (eligible : RetryNumber (regRax (traceWith e sig b j).cpu))
    (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun t c => j+1+cost ≤ t ∧ Replied w e sig b j i ip t c ∧
        Simd (traceWith e sig b j) c))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m a, j < m ∧ m ≤ l ∧ Approach w e sig b m a ∧ FpHeld i (traceWith e sig b j) a := by
  obtain ⟨t,c,long,hi,path,actual,_,rp,simd⟩ :=
    byUser plan (fun step => step.priv) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have atC := (path.traced (b₀ := b) rfl entry.here.covered).1
  by_cases block : (view c).regs[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk call pos long eligible block
    obtain ⟨m,d,lo,upper,tail,_,park,_⟩ := byUser (blockTrace call.start rp ready)
      (fun s => s.raw.kernel.priv.1) actual atC hi user
    refine ⟨m,d,by omega,upper,approachParked park,.inl ⟨park.scan.owner,?_⟩⟩
    exact tail.fold (fun _ a => Simd (traceWith e sig b j) a) simd
      fun _ _ _ _ prev _ step => prev.trans step.raw.kernel.simd
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp long block
  obtain ⟨m,d,lo,upper,tail,_,pick,res,_⟩ :=
    byUser ans (fun s => (s.guarded entry.here.boot.1).priv) actual atC hi user
  have ready := pick.ready pos res
  refine ⟨m,d,by omega,upper,approachAnswer ready,.inl ⟨ready.waitingScan.owner,?_⟩⟩
  have steps := SlotModel.SysTransition.Driver.Framed.Step.path tail
  exact steps.fold (fun _ a => Simd (traceWith e sig b j) a) simd
    fun _ _ _ _ prev _ step => prev.trans step.request.kernel.simd

end Kernel.Proofs.Direct.ProcessSwitch
