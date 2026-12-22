import Kernel.Proofs.ProcessSetupInitialService
import Kernel.Proofs.RunGuardFreshAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Assembly.Slice (RetryNumber)
open NetRun.DenialVisit (PhysicalTick VisitInvariant)
open RunGuardCold.Fresh (Replied)
set_option autoImplicit false

def ServiceVector : Prop :=
  ServiceCase (fun nr => nr = 2 ∨ nr = 3 ∨ nr = 24 ∨ nr = 30)

def DispatchTables : Prop :=
  ∀ {w e sig b j i ip k a} {h : PlatformState} {x y nr},
    AtDispatchEntry w e sig b j i ip k a → SlotModel.SysTransition.Fresh i (view a) y →
    SlotModel.SysTransition.Handler y nr 0x200cae x → Matches x (view h) →
    Frame FsRun.TableBytes (traceWith e sig b j).cpu.external h.cpu.external

def ServiceReply : Prop :=
  ∀ {w e sig b k j l n ip cost},
    ServiceAt w e sig b k j l → IssuedCall w e sig b j 0 n ip →
    RetryNumber (regRax (traceWith e sig b j).cpu) → 0 < cost →
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun t c =>
        Replied w e sig b j 0 ip t c ∧ ProcessFiles.Initial c.cpu.external) →
    ServiceCut w e sig b j l

def ServiceNonblocking : Prop :=
  ∀ {w e sig b k j l n ip t c},
    ServiceAt w e sig b k j l → IssuedCall w e sig b j 0 n ip →
    Replied w e sig b j 0 ip t c → (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock →
    ProcessFiles.Initial c.cpu.external → traceWith e sig b t = c → j+1+1 ≤ t → t ≤ l →
    ServiceCut w e sig b j l

end Kernel.Proofs.Direct.ProcessSetup
