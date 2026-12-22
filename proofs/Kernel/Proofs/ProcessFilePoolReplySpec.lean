import Kernel.Proofs.VisitDescriptorPipe2PhysicalAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (HistKeptF FilterBytes)
open RunGuardCold.Fresh (RepliedW WidePick FreshKeepW)
open NetRun.DenialVisit (Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192

def Protected (p : Addr) : Prop :=
  SlotModel.SysTransition.Driver.Framed.Protected p ∨ FsRun.Metadata p

def SafeReply : Prop :=
  ∀ {i : Fin 16} {x : View}, SlotModel.SysTransition.Reply i x →
    memLoad x.ram 0x123ff48 64 = 0x2070b2 →
    memLoad x.ram (SlotModel.SysTransition.stateCell i) 32 = 1 →
    x.regs[0] ≠ KernelObjects.Dispatch.kBlock →
    LoaderBoundary.AvoidCert Protected NetRun.Pid.Checked 14 x (fun y =>
      SlotModel.SysTransition.AtSchedule y ∧
      y.ram = memStore x.ram (SlotModel.SysTransition.raxCell i) x.regs[0])

def Preserving (P : Check) : Check :=
  fun k x y obs => P k x y obs ∧ Frame FsRun.TableBytes x.cpu.external y.cpu.external ∧
    Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external

def WideAnswer : Prop :=
  ∀ {w e sig b j i n ip l c cost}, EnvValid c6iMetalLayout e →
    Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)) →
    Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i →
    UserRun.Checked w e sig b j (traceWith e sig b j) i →
    IssuedCall w e sig b j i n ip → RepliedW w e sig b j i ip l c →
    j+1+cost ≤ l → (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock →
    Resume.PlanCost e sig (Preserving (Leaf HistKeptF w e sig)) 14 l c (fun m d =>
      (WidePick w e sig b j n i ip (view c).regs[0] cost m d ∧ Assembly.Slice.UserResources w d) ∧
        SlotModel.Ready w e d ∧
        Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external ∧
        ProcessRun.field d i ProcessRun.lm.procStateOff = 1 ∧
        Frame FilterBytes c.cpu.external d.cpu.external)

end Kernel.Proofs.Direct.ProcessFilePool
