import Kernel.Proofs.ChildRowBody
import Kernel.Proofs.ChildRowStep
import Kernel.Proofs.UserCopyCallerHandler
import Kernel.Proofs.VisitDescriptorPipe2PhysicalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildAlloc
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.Close (UsedAt)
open SlotModel.VisitDescriptor
set_option autoImplicit false

def Used (m : Ram) (p : Fin 16) : Prop :=
  ramReadU32 m (ChildRow.base p) = 1

def Guarded (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b h : PlatformState) : Check :=
  fun t a c o => Pipe2Physical.Pipe2Tick U w e sig b t a c o ∧
    ∀ p, Used h.cpu.external p → Frame (ChildRow.Body p) a.cpu.external c.cpu.external

def BodyTick (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b h : PlatformState) : Check :=
  fun t a c o => Guarded U w e sig b h t a c o ∨
    NetRun.DenialVisit.Leaf SlotModel.FsRun.FamilyFiles.VisitStatPath.HistKeptF w e sig t a c o

structure Allocation : Prop where
  plan : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {i : Fin 16} {l : Nat} {x : View},
    RunGuardCold.Fresh.Pipe2Ctx w e i a h x →
    Frame FsRun.TableBytes a.cpu.external h.cpu.external →
    ∃ n, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig
      (Guarded (UsedAt a.cpu.external) w e sig b h) n l h
      (Pipe2Physical.Pipe2Done (UsedAt a.cpu.external) w e sig b i l h x)
  rows : ∀ {src : Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {l t : Nat} {U : Fin 4 → Prop},
    CoveredPrefix e sig b l →
    Span e sig (BodyTick U w e sig b (traceWith e sig b l))
      l (traceWith e sig b l) t (traceWith e sig b t) →
    BodyTick U w e sig b (traceWith e sig b l) t
      (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
    ChildRow.RowsAt src e sig b t

end Kernel.Proofs.Direct.ChildAlloc
