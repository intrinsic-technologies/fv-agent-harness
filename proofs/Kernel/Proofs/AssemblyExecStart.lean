import Kernel.Proofs.FamilyExecPreResolveCall
import Kernel.Proofs.ProcessRunExecGuard
import Kernel.Proofs.AssemblyFamilyPlan

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Assembly.Slice (ExecClosed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {b a : PlatformState} {j k : Nat} {i : Fin 16} {ip : Addr} {x u : View}

theorem routeCaller (route : ExecRoute i x u) :
    u.regs[7] = entryAddr i ∧ memLoad u.ram 0x123ff18 64 = 0x200cae := by
  obtain ⟨y,f,keep,mem⟩ := route.fresh
  refine ⟨(keep 7 (by decide) (by decide)).trans f.proc,?_⟩
  rw [mem,← f.spAt]
  exact f.toCaller.returnWord

def ResolveStart (i : Fin 16) (x z : View) : Prop :=
  ∃ u, ExecRoute i x u ∧ AtResolveUser u.regs u.ram z

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
