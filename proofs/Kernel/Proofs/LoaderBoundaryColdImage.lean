import Kernel.Proofs.ProcRecoveryLoadStartup
import Kernel.Proofs.LoaderBoundaryColdReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.PageTable Kernel.Spec.Elf
open RoleLoader ProcRecovery
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

def ServiceOrigin (w : InitialWorld) (x : View) (m : Ram) : Prop :=
  ∃ l z a, RetainedElf w .service x l ∧ Load.Entry l.ram 0x123ff50 ∧
    Load.BootPost 0 0x123fef0 0x123ff50 l z ∧ Load.AfterStack w .service x z a ∧
    ∀ off : Nat, off < 7 → ∀ v : UInt8, userMappedByte m (elfEntry w.elfService + off) v 0 ↔
      userMappedByte z.ram (elfEntry w.elfService + off) v 0

def ServiceImage (w : InitialWorld) (model : PlatformState) (start t : View) : Prop :=
  ∃ x, Launch w model start x ∧ ConsoleReady w x t ∧ ServiceOrigin w x t.ram

variable {w : InitialWorld} {e : PlatformEnv} {model b c : PlatformState}
  {x t start : View} {m n : Ram}

theorem ServiceImage.console (h : ServiceImage w model start t) :
    ServiceConsole w model start t := by
  obtain ⟨y,launch,post,_⟩ := h
  exact ⟨y,launch,post⟩

end Kernel.Proofs.Direct.LoaderBoundary
