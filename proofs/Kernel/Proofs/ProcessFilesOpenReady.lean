import Kernel.Proofs.ProcessFilesWide
import Kernel.Proofs.ProcessFilesOpenResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

theorem openReady (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    FileAnswer w e sig b i j l := by
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denialReady ent call (by rw [nr]; unfold CheckedNumber; decide) cap lt user
  obtain ⟨t,le,app,rp,nb,long,_⟩ := openResult ent call nr cap lt (.inl user)
  exact wideReady ent call app le user rp nb long

end Kernel.Proofs.Direct.ProcessFiles
