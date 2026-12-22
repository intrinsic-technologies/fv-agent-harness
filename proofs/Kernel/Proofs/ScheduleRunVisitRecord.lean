import Kernel.Proofs.ScheduleRunVisit
import Kernel.Proofs.RunNmiLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

abbrev Logged (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Registry.PC.protect (Recorded e sig P)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n : Nat}
  {b c : PlatformState} {o : StepObs} {P Q : Check} {i : Fin 16} {R : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem Logged.span (path : Span e sig (Logged e sig P) k b j c) :
    Span e sig P k b j c :=
  path.map fun _ _ _ _ _ h => h.1.1

omit [Kernel.Proofs.NetworkConfig] in
theorem Logged.mxcsr (path : Span e sig (Logged e sig P) k b j c)
    (ok : FxState.ValidMXCSR b.cpu.MXCSR) : FxState.ValidMXCSR c.cpu.MXCSR :=
  Recorded.mxcsr (P := P) (path.map fun _ _ _ _ _ h => h.1) ok

omit [Kernel.Proofs.NetworkConfig] in
theorem Logged.lift (plan : Resume.PlanCost e sig (Logged e sig P) n k b R)
    (f : ∀ {l a d r}, P l a d r → Q l a d r) :
    Resume.PlanCost e sig (Logged e sig Q) n k b R :=
  plan.map fun _ _ _ _ _ h => ⟨⟨f h.1.1,h.1.2⟩,h.2⟩

theorem Logged.startTick (h : Logged e sig (StartDetail w e sig) k b c o)
    (model : PlatformState) : Assembly.Tick w e sig model k b c o :=
  h.1.1.tick model fun _ _ => h.1.2.control.text h.1.1.priv.1

theorem Logged.changeTick (h : Logged e sig (ChangeDetail w e sig i) k b c o)
    (model : PlatformState) : Assembly.Tick w e sig model k b c o :=
  h.1.1.tick model fun _ _ => h.1.2.control.text h.1.1.check.priv.1

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {model b c : PlatformState} {o : StepObs} {i : Fin 16} {ip sp : Addr} {online : Bool}

theorem FreshStep.tables (h : FreshStep w e sig k b c o) : UserRun.TableFrame b c :=
  Registry.LaunchStep.tables (w := w) (e := e) (sig := sig) (k := k) (o := o)
    (h.checked.imp_right fun x => x.1)

theorem VisitStep.tables (h : VisitStep w e sig i k b c o) : UserRun.TableFrame b c :=
  h.elim (fun r => r.check.descriptors) FreshStep.tables

theorem VisitStep.priv (h : VisitStep w e sig i k b c o) : b.cpu.CPL = 0 :=
  h.elim (fun r => r.check.priv.1) (fun r => r.checked.priv)

theorem VisitStep.loggedTick (h : Logged e sig (VisitStep w e sig i) k b c o)
    (model : PlatformState) : Assembly.Tick w e sig model k b c o :=
  h.1.1.tick model fun _ _ => h.1.2.control.text h.1.1.priv

theorem FreshVisit.atUser (out : FreshVisit w e sig i ip sp k b l c)
    (mx : FxState.ValidMXCSR c.cpu.MXCSR)
    (word : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    UserRun.AtUser w sig l i c := by
  obtain ⟨_,_,_,_,path,_,_,_,_,_,entry,_⟩ := out
  exact entry.atUser (entry.data.mxcsr ▸ mx) ((UserRun.TableFrame.block path).gdt word)

theorem Visit.atUser (v : Visit w e sig i ip sp k b l c)
    (fr : UserRun.TableFrame model b) (hb : Booted pin w e model)
    (mx : FxState.ValidMXCSR c.cpu.MXCSR) : UserRun.AtUser w sig l (successor i) c := by
  obtain ⟨_,a,_,_,path,_,_,fresh⟩ := v
  have gdt : UserRun.TableFrame model a :=
    path.fold (fun _ u => UserRun.TableFrame model u) fr
      fun _ _ _ _ prev _ step => prev.trans step.check.descriptors
  exact fresh.atUser mx (gdt.gdt (UserInstr.placeholder_boot hb))

theorem Visit.userCut (v : Visit w e sig i ip sp k b l c)
    (hb : Booted pin w e model) (fr : UserRun.TableFrame model b)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (path : Span e sig (Logged e sig (VisitStep w e sig i)) k b l c) :
    UserRun.AtUser w sig l (successor i) c ∧ UserRun.TableFrame model c :=
  ⟨v.atUser fr hb (Logged.mxcsr path mx),
    path.fold (fun _ u => UserRun.TableFrame model u) fr
      fun _ _ _ _ prev _ step => prev.trans step.1.1.tables⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
