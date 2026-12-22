import Kernel.Proofs.ProcessOutsideHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def Region (u : Files.Inode) (p : Addr) : Prop :=
  Window (0x222ae0 + 8296 * u.val) 16 p ∨
  Window (0x222ae0 + 8296 * u.val + 104) 8192 p ∨
  c6iMetalLayout.ramfsPool.contains p

def Live (e : PlatformEnv) (sig : SignalSchedule) (l : Nat) (h : PlatformState)
    (t : Nat) (c : PlatformState) : Prop :=
  ∀ u : Files.Inode, 0 < Files.size c.cpu.external u →
    Span e sig (fun _ a d _ => Frame (Region u) a.cpu.external d.cpu.external) l h t c

def Permitted : Prop :=
  ∀ {w e sig b j i n ip l h}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = 4 →
    ProcessFiles.Arrived w e sig b j i ip 4 l h →
    ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0 →
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (fun _ a _ _ => a.cpu.CPL = 0) cost l h (fun t c =>
      RunGuardCold.Fresh.RepliedW w e sig b j i ip t c ∧
      (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Live e sig l h t c)

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
