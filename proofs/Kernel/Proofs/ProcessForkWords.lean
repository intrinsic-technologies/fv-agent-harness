import Kernel.Proofs.ProcessForkReplay
import Kernel.Proofs.ProcessForkTools
import Kernel.Proofs.ProcessFilesWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : Kernel.Spec.Execution.SignalSchedule}
  {b : PlatformState} {p q : Fin 16} {k j n l : Nat} {ip : Addr}

theorem forkReplay : ForkReplay w e sig b := by
  intro f p n ip l ent call nr lt user
  exact forkReceipt ent call nr lt user

section
open Kernel.Proofs.Checked.Execution

theorem ForkReceipt.words (receipt : ForkReceipt w e sig b p ip j l) :
    FileWords w e sig b p j l := by
  obtain ⟨t,m,x,lt,le,app,reads,words,ready,_⟩ := receipt
  exact ⟨t,m,x,lt,le,app,reads,words,ready⟩

theorem forkWords (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 22)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    FileWords w e sig b p j l :=
  (forkReceipt ent call nr lt user).words

end

open Kernel.Spec.Execution
open ProcessView (User Call nr pid)
open ProcessView.Files (Applied)

end Kernel.Proofs.Direct.ProcessFiles
