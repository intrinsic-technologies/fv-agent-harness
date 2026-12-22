import Kernel.Proofs.AssemblyDriver
import Kernel.Proofs.UserRunAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {S : Invariant}
  {k : Nat} {b c : PlatformState} {i : Fin 16}

theorem Driver.userAt (d : Driver S) (p : RunSecurity.At ExecutionInvariant w e sig b k c)
    (user : c.cpu.CPL = 3) :
    Here w e sig b k c ∧ S w e sig b k c ∧ ∃ slot, User w e sig b k c slot := by
  have actual := d.atIndex p.boot p.covered p.state
  rcases actual.inv.2 with early | focus
  · have pre := RunCold.nextPath p.boot (RunCold.plan p.boot sig) RunCold.Finish.text early
    have priv := ((Nmi.cold pre).sub (Nat.le_succ k)).ring p.boot
    rw [p.state,user] at priv
    contradiction
  cases focus with
  | stopped s stop =>
    refine ⟨⟨p.boot,p.covered,p.state,⟨p.inv.1,.stop stop⟩,p.intact,p.cfg⟩,s,?_⟩
    exact stop.userOnly.resolve_left fun priv => by rw [user] at priv; contradiction
  | inside seg _ interval atC =>
    have priv := (seg.read interval p.covered).2.kernel
    rw [atC,user] at priv
    contradiction

end Kernel.Proofs.Direct.Assembly
