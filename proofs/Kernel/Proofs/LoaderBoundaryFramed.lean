import Kernel.Proofs.LoaderBoundaryDirectionSites
import Kernel.Proofs.LoaderBoundaryRoleCall
import Kernel.Proofs.EntryRestoreHandoffRoles
import Kernel.Proofs.RegistryPCBoundary
import Kernel.Proofs.RegistryPCHigh
import Kernel.Proofs.LoaderBoundaryDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {x : View} {i j n m : Nat} {o : StepObs}
  {Q R : View → Prop} {S : Resume.Post} {reg : Regs}

theorem pcDma (hw : valid w) (h : PC.Tracked RoleWrites w e sig i b c o) :
    DmaTracked RoleWrites w e sig i b c o := by
  obtain ⟨tracked,low|high⟩ := h
  · rcases low with ⟨_,_,iss⟩ | pause
    · exact ⟨tracked,iss.cpuDma hw,iss.register hw tracked.2.quiet.2.2⟩
    · exact ⟨tracked,pauseDma pause,pauseRegister pause⟩
  · exact ⟨tracked,highDma hw (RoleWrites.noDma hw) high,highRegister high⟩

theorem pcES (path : Span e sig (PC.framed (PC.Tracked RoleWrites w e sig)) i b j c) :
    c.cpu.ES = b.cpu.ES := by
  refine path.fold (fun _ u => u.cpu.ES = b.cpu.ES) rfl ?_
  intro _ _ _ _ prior edge step
  exact (step.1.1.2.elim (lowES edge) highES).trans prior

abbrev LoaderStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  PC.framed (DmaTracked RoleWrites w e sig)

def Arrival (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (Q : View → Prop)
    (c : PlatformState) : Prop := Joined w e b Q c ∧ StringReady c

end Kernel.Proofs.Direct.LoaderBoundary
