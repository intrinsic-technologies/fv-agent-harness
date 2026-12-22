import Kernel.Proofs.NicAdminMacVisit
import Kernel.Proofs.NicAdminMacLaunch
import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.ScheduleRunVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k l n : Nat} {o : StepObs}
  {i : Fin 16} {ip entry sp : Addr} {Q : Resume.Post}

theorem starting (s : Schedule.StartCheck w e sig k a c o)
    (r : Schedule.Record e sig k a c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] :=
  s.launch.elim (fun step => ordinary step r.safe) (fun ctl => control ctl s.log)

theorem changing (env : EnvValid c6iMetalLayout e)
    (s : Schedule.ChangeDetail w e sig i k a c o) (r : Schedule.Record e sig k a c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] := by
  rcases s with sv | start
  · have log := sv.replays env
    rcases sv with kernel | ⟨_,_,_,_,fx⟩
    · exact ordinary kernel r.safe
    · exact save fx log
  · exact starting start.toStartCheck r

theorem visiting (env : EnvValid c6iMetalLayout e)
    (s : Schedule.Recorded e sig (SlotModel.Schedule.VisitStep w e sig i) k a c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] :=
  s.1.elim (fun step => changing env step s.2) (fun step => returned step.checked s.2.safe)

theorem Continuing.visit (pre : Continuing w e sig b k)
    (hb : Booted pin w e b) (hist : MacLog.At w e sig b k)
    (out : PidVisit w e sig b j n i ip k a)
    (plan : Resume.PrefixPlan e sig (Registry.PC.protect (Schedule.Recorded e sig
      (SlotModel.Schedule.VisitStep w e sig i))) k a Q) :
    Resume.PrefixPlan e sig (fun t x y obs =>
      Assembly.Tick w e sig b t x y obs ∧ MacLog.Checks w e sig b t) k a
      (fun t z => Q t z ∧ Continuing w e sig b t ∧ MacLog.At w e sig b t) := by
  have path := pre.prefix hb.1 hist out.index.2.1 out.index.2.2 plan
    (fun h => visiting hb.2.1 h.1)
  apply path.map
  rintro t x y obs _ ⟨⟨⟨act,r⟩,_⟩,log⟩
  have priv : x.cpu.CPL = 0 :=
    act.elim (fun h => h.check.priv.1) (fun h => h.checked.priv)
  exact ⟨act.tick b (fun _ _ => r.control.text priv),log⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
