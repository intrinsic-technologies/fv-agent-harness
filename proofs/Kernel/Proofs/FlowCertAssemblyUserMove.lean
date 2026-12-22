import Kernel.Proofs.FlowCertAssemblyUserAdvance
import Kernel.Proofs.AssemblyDriver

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

variable {S : Invariant}

theorem User.move (src : User w e sig b k x i) (p : Here w e sig b k x)
    (step : UserRun.Step w e sig b k x i)
    (next : let y := traceWith e sig b (k+1)
            let o := obsWith e sig b k
            UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
              (UserRun.AtUser w sig (k+1) i y → Device w e sig b (k+1) y ∧ S w e sig b (k+1) y) ∧
              (UserRun.AtTrap w sig (k+1) i y → S w e sig b (k+1) y) ∧
              (∀ n ip, SlotModel.SysTransition.IssuedCall w e sig b k i n ip → S w e sig b (k+1) y) ∧
              (∀ z r, RunNmi.UserRoundTrip i w e sig k x y z o r → S w e sig b (k+1) y)) :
    Move S w e sig b k x := by
  refine ⟨step.checked.replay,step.advance (I := Focus S) ?_⟩
  intro y o tr
  obtain ⟨_,atY,obs⟩ := tr.edge.actual p.atIndex p.covered
  subst y o
  obtain ⟨user,trap,call,nmi⟩ := next tr (tr.userEdge p step.checked src.system.device.boundary)
  rcases tr.route with (cpu | fault | ⟨n,ip,issued⟩) | ⟨z,r,irq⟩
  · obtain ⟨d,h⟩ := user cpu
    exact .stopped h (.user (src.nextAt p tr step.checked cpu d))
  · exact .stopped (trap fault) (.trap src p.atIndex tr fault)
  · have req := src.issuedAt p tr issued
    exact .stopped (call n ip req) (.syscall src p.atIndex req)
  · exact .stopped (nmi z r irq) (.userNmi src p.atIndex irq)

theorem User.callMove {n : Nat} {ip : Addr}
    (src : User w e sig b k x i) (p : Here w e sig b k x)
    (edge : Edge e sig k x (traceWith e sig b (k+1)) (obsWith e sig b k))
    (check : UserRun.UserEdge w e sig b i k x (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : SlotModel.SysTransition.IssuedCall w e sig b k i n ip)
    (out : S w e sig b (k+1) (traceWith e sig b (k+1))) : Move S w e sig b k x :=
  ⟨check.replay,.inr ⟨_,_,edge,check.run,check.control,.stopped out (.syscall src p.atIndex call)⟩⟩

theorem User.nmiMove (src : User w e sig b k x i) (p : Here w e sig b k x)
    (trip : RunNmi.UserRoundTrip i w e sig k x y z o r) (out : S w e sig b (k+1) y) :
    Move S w e sig b k x :=
  ⟨trip.modelEnter,.inr ⟨y,o,trip.trip.enter,trip.runEnter,trip.handlerControl,
    .stopped out (.userNmi src p.atIndex trip)⟩⟩

theorem User.normalMove (src : User w e sig b k x i) (p : Here w e sig b k x)
    (tr : UserRun.Transition w e sig b k x i y o) (log : UserRun.UserEdge w e sig b i k x y o)
    (cpu : UserRun.AtUser w sig (k+1) i y) (d : Device w e sig b (k+1) y)
    (keep : User w e sig b (k+1) y i → S w e sig b (k+1) y) : Move S w e sig b k x := by
  have u := src.nextAt p tr (log.user src.cpu.ready.slot.user.cpl).1 cpu d
  exact ⟨log.replay,.inr ⟨y,o,tr.edge,tr.run,tr.control,.stopped (keep u) (.user u)⟩⟩

end Kernel.Proofs.Direct.Assembly
