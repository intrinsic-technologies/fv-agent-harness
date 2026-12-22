import Kernel.Proofs.UserCopyRunLow
import Kernel.Proofs.HighCertRanges
import Kernel.Proofs.HighCertShadow

namespace Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.HighCert (OffKey Protects)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {i : Fin 16} {q len s : Addr} {m : Ram}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}

theorem Low.offKey (b : Low i q len s m) (hw : valid w) : OffKey w q len.toNat :=
  OffKey.low hw (Nat.le_trans b.high (by decide))

def slotStores (wr : Bool) (i : Fin 16) (a : Addr) (_ : UInt8) :=
  wr = true ∧ (c6iMetalLayout.slotRange i).contains a

theorem slotStores.protects (hw : valid w) (wr : Bool) (i : Fin 16) :
    Protects w (slotStores wr i) :=
  fun _ _ hit fixed => (UserRun.fixed_away (i := i) hw fixed).1 hit.2

theorem Low.protects (hw : valid w) (safe : Protects w J) :
    Protects w (fun a v => Workspace a ∨ J a v) :=
  fun a v hit fixed => safe a v (hit.resolve_left (Workspace.fixed hw fixed)) fixed

theorem origin_outside {pc : Addr} {op : Form}
    (site : HighCert.Origin D (fun a v => Workspace a ∨ J a v) x pc op) :
    HighCert.Origin D J x pc op := by
  have change : HighCert.Recorded (fun a v => Workspace a ∨ J a v) x op →
      HighCert.Recorded J x op :=
    fun log t a v mem off => (log t a v mem off).resolve_left off
  cases site with
  | direct h => exact .direct h
  | memory h log => exact .memory h (change log)
  | dma h log => exact .dma h (change log)

theorem guarded_outside {n : Nat} {Q : View → Prop}
    (h : HighCert.Guarded w D (fun a v => Workspace a ∨ J a v) n x Q) :
    HighCert.Guarded w D J n x Q := by
  induction h with
  | done h => exact .done h
  | step site pub eq guard _ ih =>
    refine .step (origin_outside site) pub eq guard ?_
    intro t log
    exact ih t (fun a v mem off => .inr (log a v mem off))

end Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk
