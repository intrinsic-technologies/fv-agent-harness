import Kernel.Proofs.ProcessFileRegularAnswer
import Kernel.Proofs.PrepMapSeekEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false

abbrev Result := InitialWorld → PlatformEnv → SignalSchedule → PlatformState →
    Nat → Fin 16 → Addr → Resume.Post

def AtResult (P : Ram → Prop) (stop : Result) : Prop :=
  ∀ {w e sig b j i n ip t c}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → stop w e sig b j i ip t c →
    P (traceWith e sig b j).cpu.external → P c.cpu.external

def ReplyFrame (P : Ram → Prop) : Prop :=
  ∀ {i m n}, Frame (SlotModel.SysSeek.preserved i) m n → P m → P n

end Kernel.Proofs.Direct.ProcessFiles.Regular
