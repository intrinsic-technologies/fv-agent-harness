import Kernel.Proofs.LoaderBoundaryFramed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i : Nat} {Q R : View → Prop} {S : Resume.Post}

theorem Joined.weaken (h : Joined w e b Q c) (f : ∀ y, Q y → R y) : Joined w e b R c := by
  obtain ⟨linked,area,y,post,mt,fr⟩ := h
  exact ⟨linked,area,y,f y post,mt,fr⟩

theorem Arrival.weaken (h : Arrival w e b Q c) (f : ∀ y, Q y → R y) : Arrival w e b R c :=
  ⟨h.1.weaken f,h.2⟩

end Kernel.Proofs.Direct.LoaderBoundary
