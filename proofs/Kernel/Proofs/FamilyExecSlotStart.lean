import Kernel.Proofs.AssemblyExecStart
import Kernel.Proofs.ProcessRunExecDenyFramed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Assembly.Slice (ExecClosed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartChecked toResolveExec
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartChecked toResolveUser
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartFramed toResolveExec
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartFramed toResolveUser

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

theorem resolveStartS (o : SysTransition.Origin s j i ip x)
    (nr : regRax (s j).cpu = 23) (cap : ¬ ExecClosed i s j) :
    SysTransition.Driver.Framed.Safe.Proof 210 x (ResolveStart i x) := by
  apply AvoidCert.bind (k := 27) (DenyFramed.exec_route o nr)
  intro u route
  apply AvoidCert.bind (k := 17) (DenyFramed.exec_branch route o)
  rintro y ⟨pc,h⟩
  have yes : field (s j) i lm.procFsCapOff ≠ 0 := cap
  rw [ite_eq_right yes] at pc
  apply AvoidCert.bind (k := 12) (StartFramed.toResolveExec pc h)
  intro z setup
  exact (StartFramed.toResolveUser setup).weaken fun _ out => ⟨u,route,out⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
