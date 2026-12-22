import Kernel.Proofs.RunGuardPhysicalReapSaved
import Kernel.Proofs.RunGuardPhysicalTrapEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick)
open NetRun.DenialVisit (Waiting ServiceCut)
open SlotModel.FaultDispatch (Resources ExitStack cleanupCost idle_scan)
open SlotModel.ProcessRun (releaseCost)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d f g : PlatformState} {k l m : Nat} {i : Fin 16} {ret : Addr}
  {v : Int} {hv : Hardware v}

open SlotModel.SysTransition (SavedFrame)

theorem TrapExit.serviceSaved (exit : TrapExit w e sig b k x y i v hv l d) :
    Frame (SavedFrame 0) y.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,_,dispatched,_,_,ex⟩ := exit.history
  refine (dispatched.arrived.frame.mono (Q := SavedFrame 0) ?_).trans (ex.run.frame.mono ?_)
  · intro p hp
    refine ⟨hp.input,?_⟩
    unfold SavedFrame Window at hp
    rw [Schedule.procTF_nat] at hp
    unfold Window
    omega
  intro p hp
  refine ⟨.inl hp.input,?_⟩
  unfold SavedFrame Window at hp
  rw [Schedule.procTF_nat] at hp
  unfold Window
  omega

theorem TrapFailure.badService (h : TrapFailure w e sig b x i ret l f m g)
    (svc : ServiceCut (traceWith e sig b) l) : ServiceCut (traceWith e sig b) m := by
  obtain ⟨_,bad,mt⟩ := h.out
  obtain ⟨cv,atF,_⟩ := h.src.edges.traced (b₀ := b) rfl covered_zero
  have roles := ServiceRoles.frame (x := f) (y := g)
    ((ReapStable.rejected bad mt.ordinary).mono fun _ hp => .inr (.inl hp))
  exact roles.kernel svc atF cv h.path (fun s => s.1.1.1.priv.2)
    (serviceSavedRejected bad mt.ordinary)

end Kernel.Proofs.Direct.RunGuardCold
