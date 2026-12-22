import Kernel.Proofs.HighCertScheduled
import Kernel.Proofs.HighCopy
import Kernel.Proofs.HighCopyArgs

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a d dst s ret src : Addr} {b c : PlatformState} {x y : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

def Backing (m m' : Ram) : Prop := ∀ p, (peek m p).isSome → (peek m' p).isSome

theorem copied {P : Addr → Prop} (rel : Matches D y (view c))
    (out : n ≠ 0 → Region P x.ram dst d n) (sub : ∀ p, P p → Readable p)
    (wr : HighCopy.Stable D d n) (bytes : PrepCopy.Copied x.ram y.ram d a n) :
    PrepCopy.Copied x.ram c.cpu.external d a n := by
  intro i hi
  have support := (out (by omega)).support sub wr i hi
  exact (rel.mem _ support).trans (bytes i hi)

def FillJournal (d : Addr) (n : Nat) (v : UInt8) (p : Addr) (b : UInt8) :=
  ∃ k < n, p = d + bump k ∧ b = v

end Kernel.Proofs.Direct.HighCert
