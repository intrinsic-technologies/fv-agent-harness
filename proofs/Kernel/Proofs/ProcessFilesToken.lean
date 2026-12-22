import Kernel.Proofs.AssemblyLiveReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Token
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall OutsideCall)
open SlotModel.Schedule (HeldBytes)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false

/-- Each step of the service's token read leaves the file system and peer slots intact. -/
structure Tick (_k : Nat) (a c : PlatformState) (_o : StepObs) : Prop where
  priv : a.cpu.CPL = 0
  files : Frame Registry.fileBytes a.cpu.external c.cpu.external
  tables : UserRun.TableFrame a c
  slot : ∀ v, v ≠ (0 : Fin 16) → Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external
  records : Frame FsRun.TableBytes a.cpu.external c.cpu.external
  pool : Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external

/-- Observations at the reply used by the file, child and context switch proofs. -/
structure Finish (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j l : Nat) (c : PlatformState) : Prop where
  stop : AnswerStop w e sig b j 0 l c
  roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external c.cpu.external
  records : Frame (fun p => FsRun.Records p ∧ OutsideCall 0 p)
    (traceWith e sig b j).cpu.external c.cpu.external
  held : ∀ v, v ≠ 0 → Frame (HeldBytes v) (traceWith e sig b j).cpu.external c.cpu.external
  fx : ∀ v, Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external c.cpu.external

def Plan : Prop :=
  ∀ {w e sig b j n ip}, PhysicalEntry LiveQueueVisits w e sig b j 0 →
    IssuedCall w e sig b j 0 n ip → regRax (traceWith e sig b j).cpu = 36 →
    Transport.service KernelLinkMap.pinned (traceWith e sig b) j →
    ∃ m, Resume.PlanCost e sig Tick m (j+1) (traceWith e sig b (j+1)) (Finish w e sig b j)

end Kernel.Proofs.Direct.ProcessFiles.Token
