import Kernel.Proofs.FlowCertAssemblyUserStep
import Kernel.Proofs.AssemblyRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

theorem hereNext (p : Here w e sig b k x) (edge : Edge e sig k x y o)
    (run : RunEdge w e sig k x y o) (control : RunControl y) (out : Stop w e sig b (k+1) y) :
    Here w e sig b (k+1) y := by
  obtain ⟨cov,actual,_⟩ := edge.actual p.atIndex p.covered
  exact ⟨p.boot,cov,actual,⟨p.inv.1.snoc edge run,.stop out⟩,
    ⟨p.intact.frame.trans run.frame,control.text,control.masked⟩,
    edge.timing.2.2.1.trans p.cfg⟩

theorem User.onInstruction (src : User w e sig b k x i) (p : Here w e sig b k x)
    (tr : UserRun.Transition w e sig b k x i y o)
    (log : UserRun.UserEdge w e sig b i k x y o) (cpu : UserRun.AtUser w sig (k+1) i y)
    (d : Device w e sig b (k+1) y) :
    Advance w e sig b k x ∧ User w e sig b (k+1) y i ∧ Here w e sig b (k+1) y := by
  have chk := (log.user src.cpu.ready.slot.user.cpl).1
  have user := src.nextAt p tr chk cpu d
  exact ⟨⟨log.replay,.inr ⟨y,o,tr.edge,tr.run,tr.control,.stop (.user user)⟩⟩,user,
    hereNext p tr.edge tr.run tr.control (.user user)⟩

end Kernel.Proofs.Direct.Assembly
