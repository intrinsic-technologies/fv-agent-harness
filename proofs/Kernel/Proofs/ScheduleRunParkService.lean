import Kernel.Proofs.ScheduleRunParkDispatchCut
import Kernel.Proofs.ScheduleRunParkScanPhysical
import Kernel.Proofs.AssemblyServiceWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalPlan AtCut ServiceWait)
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (procWord Waiting)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {start k first n j : Nat} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool}

theorem ParkEntry.serviceOrigin (p : ParkEntry w e sig b u ret idle first n flag k x)
    (prior : ServiceWait (traceWith e sig b) k)
    (zero : roundSlot first n = 0)
    (allowed : (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30]) :
    ∃ j0, Waiting (traceWith e sig b) j0 k := by
  refine prior.handler (nr := procWord (roundSlot first n) x.cpu.external 14) ?_ ?_ allowed
  · rw [p.facts.actual,← zero]
    exact UInt32.toBitVec_inj.mp
      ((ProcessRun.field_load x (roundSlot first n) (off := 688) (by decide)).symm.trans p.blocked)
  · rw [p.facts.actual,zero]

theorem ParkHandler.serviceAt (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (dispatch : ParkDispatchCut w e sig (roundSlot first n) (retrySp idle) k x j a)
    (origin : roundSlot first n = 0 →
      (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
      ∃ j0, Waiting (traceWith e sig b) j0 k) :
    roundSlot first n = 0 →
      (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j := by
  intro zero nr
  obtain ⟨_,wait⟩ := origin zero nr
  exact h.blockedAtHandler zero wait dispatch

theorem ParkEntry.handlerServicePhysical (p : ParkEntry w e sig b u ret idle first n flag k x)
    (cut : AtCut H w e sig b start k x) (carry : ParkCarry H)
    (origin : roundSlot first n = 0 →
      (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
      ∃ j0, Waiting (traceWith e sig b) j0 k) :
    PhysicalPlan H w e sig b (fun j a =>
      ParkHandler w e sig b u ret idle first n flag k x j a ∧
      (roundSlot first n = 0 →
        (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
        Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j)) k x := by
  obtain ⟨d,pos,path⟩ := p.handlerCutTrace
  have scan := path.map (Q := ParkScanTick w e sig none) fun _ _ _ _ _ s => parkDispatchScan s
  refine ⟨d,by omega,(carry.scanPlan cut p.facts.seen p.facts.common.device
    p.facts.registered scan).weaken ?_⟩
  rintro j a ⟨_,entry,dispatch⟩
  exact ⟨entry,entry.serviceAt dispatch origin⟩

end Kernel.Proofs.Direct.RunGuardCold
