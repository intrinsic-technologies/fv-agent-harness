import Kernel.Proofs.ChildBirthAppliedSpec
import Kernel.Proofs.ChildCreateSpec
import Kernel.Proofs.ChildRow
import Kernel.Proofs.ChildCreateDup
import Kernel.Proofs.ChildCreatePreserve
import Kernel.Proofs.FsRecoverySysCloseRetains
import Kernel.Proofs.ProcessFilesClose
import Kernel.Proofs.FsRecoverySysCloseRetained

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
namespace Kernel.Proofs.Direct.ChildBirth
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.SysClose (room handler_frame tables_outside)
open SlotModel.FsRecovery.Close (Retains)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessFiles (CloseAt closeResult unique)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {j t n : Nat} {i row : Fin 16} {ip : Addr}

theorem closeKeeps (ans : CloseAt w e sig b j i ip t c) :
    Retains (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,src,_,_,x,_,_,_,fresh,hd,_,_,_,_,_,_,_,_,v,ex,_,vm⟩ := ans
  have pre : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
      ((fresh.frame.mono fun _ hp => tables_outside hp i).trans
        ((handler_frame fresh hd).mono fun _ hp => FsRun.TableBytes.records hp))
  have post : Frame FsRun.TableBytes v.ram c.cpu.external :=
    vm.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)
  exact (Retains.of_frame pre).trans ((ex.retains room).trans (.of_frame post))

end Kernel.Proofs.Direct.ChildBirth
