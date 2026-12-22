import Kernel.Proofs.BlockedOriginAdvanceSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192

def UserHistory : Prop :=
  ∀ {w e sig b d}, Booted pin w e b → CoveredPrefix e sig b d →
    (traceWith e sig b d).cpu.CPL = 3 → Sleepers w e sig b d (traceWith e sig b d)

def FreshCarries : Prop :=
  ∀ {w e sig b v j l y}, NewOrCarried w e sig b v j l y →
    Sleepers w e sig b j (traceWith e sig b j) → Sleepers w e sig b l y

def CallbackByUser : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a l},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let number := procWord i x.cpu.external 14
    Sleepers w e sig b d x → ParkPrefix first n x.cpu.external →
    ParkDispatchCut w e sig i (retrySp idle) d x t a →
    t ≤ l → CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
    ∃ m r y, t < r ∧ r ≤ l ∧ ParkReturn w e sig b u ret idle flag number t a m r y ∧
      BodyHistory e sig b i number t a r y

end Kernel.Proofs.Direct.PipeRetry
