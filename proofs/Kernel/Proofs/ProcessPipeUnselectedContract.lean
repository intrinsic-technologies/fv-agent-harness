import Kernel.Proofs.ProcessPipeCallInterface
import Kernel.Proofs.ProcessPipeCallSub
import Kernel.Proofs.PrepQuietReadFiles
import Kernel.Proofs.CheckedRefinement

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def ScalarSource (w : InitialWorld) (a : PlatformState) (i : Slot) (wr : Bool)
    (sp ret : Addr) : Prop :=
  if wr then DwordCompare.Write.Source w i sp ret (view a) else
    SysRead.Caller sp ret (view a) ∧ SysRead.Stack sp ∧ SysRead.Resident a.cpu.external i ∧
    SysRead.Files w a.cpu.external ∧ (view a).regs[7] = Transport.proc .pinned i ∧ ret ≠ 0x202520

def ScalarOutput (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) (i : Slot)
    (wr : Bool) (sp ret : Addr) : Resume.Post := fun _ c =>
  SlotModel.HighCert.TrapResult (fun _ => False) w e a (handlerPost w a i wr sp ret) c ∧
    Direct.SysTransition.kernelCode c.cpu.CS

def ScalarEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (start : PlatformState) (i : Slot) (wr : Bool) : Check := fun t a c o =>
  ReadCheck (i ≠ 0) (NonRow PhysKeep) (handlerStores w i wr) w e sig t a c o ∧
  ∀ s : TraceStates, s t = a → s (t+1) = c → ∀ p,
    Rings.count s (t+1) p ≠ Rings.count s t p →
    selected start.cpu.external i start.cpu.GPR[6] p wr

def ScalarPlans : Prop :=
  ∀ {w e sig b u a i wr sp ret}, EnvValid c6iMetalLayout e → Refinement.Match e sig b →
    CoveredPrefix e sig b u → traceWith e sig b u = a →
    SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    ScalarSource w a i wr sp ret →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (ScalarEdge w e sig a i wr) n u a
      (ScalarOutput w e a i wr sp ret)

end Kernel.Proofs.Direct.ProcessPipeCall
