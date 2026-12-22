import Kernel.Proofs.FamilyForkEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b d : PlatformState}
  {s : TraceStates} {j l : Nat} {p : Fin 16} {rs : Regs} {y : View}

def PrepP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p : Fin 16) : Check :=
  fun t a c o => FStep w e sig t a c o ∨
    Direct.Schedule.Family.Ctl (Direct.Schedule.Family.SaveP w e sig p) t a c o

theorem PrepP.park (he : EnvValid c6iMetalLayout e) (hw : valid w) {t : Nat}
    {a c : PlatformState} {o : StepObs} (edge : Edge e sig t a c o) (h : PrepP w e sig p t a c o)
    (model : PlatformState) : RunGuardCold.ParkTick w e sig model t a c o :=
  h.elim (fun g => FStep.park hw g) fun g => Direct.Schedule.Family.SaveP.park he hw edge g model

def PrepScratch (p : Fin 16) (q : Addr) : Prop := Window 0x123fee8 8 q ∨ FxState.Save.region p q

def PrepDoneP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (rs : Regs)
    (m : Ram) (p : Fin 16) (l : Nat) (d : PlatformState) (t : Nat) (f : PlatformState) : Prop :=
  Span e sig (PrepP w e sig p) l d t f ∧ ∃ c : Fin 16, p ≠ c ∧ 3 ≤ c.val ∧
    memLoad m (fieldAddr c 688) 32 = 0 ∧
    Selected w e p f ∧ Kept d f ∧ DataKept d f ∧ f.cpu.MXCSR = d.cpu.MXCSR ∧
    FlowCert.DmaBacked f.cpu.external ∧ CopySource rs p c (view f) ∧
    ForkResources p f.cpu.external ∧
    Frame (fun q => Inputs q ∧ ¬ PrepScratch p q) d.cpu.external f.cpu.external

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
