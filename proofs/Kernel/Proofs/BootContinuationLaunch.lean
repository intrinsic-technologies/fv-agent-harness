import Kernel.Proofs.BootContinuationFirst
import Kernel.Proofs.RegistryLaunchPlan
import Kernel.Proofs.UserRunPath
import Kernel.Proofs.ScheduleRunIretReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {model b c : PlatformState}
  {sig : SignalSchedule} {i j : Nat} {on : Bool} {ip sp : Addr}

theorem FirstEntry.registry (out : FirstEntry e sig model b ip sp j c)
    (h : Registry.Scheduled w e sig model on i b)
    (path : Resume.PlanCost e sig (Registry.PC.protect (Registry.LaunchStep w e sig)) 157 i b
      (Registry.Returned w e sig model on ip sp (SysTransition.sanitize 2)))
    (atJ : traceWith e sig model j = c) (le : i ≤ j) :
    Span e sig (Registry.PC.protect (Registry.LaunchStep w e sig)) i b j c ∧
      Registry.Returned w e sig model on ip sp (SysTransition.sanitize 2) j c := by
  rcases path.until (Nat.le_succ_of_le le) with ⟨t,d,steps,_,_,done⟩ | ⟨d,steps⟩
  · have same := done.launch.first.unique out.first
    subst t
    have eq := done.state.symm.trans atJ
    subst d
    exact ⟨steps,done⟩
  · have check := ((steps.traced h.state h.covered).2.2 j le (Nat.lt_succ_self _)).1
    have priv : (traceWith e sig model j).cpu.CPL = 0 :=
      check.elim (fun q => q.priv.1) fun q => q.ready.core.priv
    have user := out.first.1
    rw [priv] at user
    contradiction

theorem FirstEntry.atUser (out : FirstEntry e sig model b ip sp j c)
    (done : Registry.Returned w e sig model on ip sp (SysTransition.sanitize 2) j c)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff)
    (mx : FxState.ValidMXCSR c.cpu.MXCSR) : UserRun.AtUser w sig j 0 c := by
  obtain ⟨k,x,rfl,wait,act,rfl⟩ := done.issue
  exact ⟨out.user,(act.control wait.inputState.ready).support,
    ⟨out.user.nonCode,out.user.flatStack,mx⟩,.clear (fun p => act.clear p),out.tables.gdt gdt⟩

end Kernel.Proofs.Direct.BootPair
