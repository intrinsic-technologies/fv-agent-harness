import Kernel.Proofs.ProcRecoveryLoadEntry
import Kernel.Proofs.ProcRecoveryLoadStackMap
import Kernel.Proofs.RoleLoaderValidateLoad

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Elf RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {r : Role} {x y z u : View} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop}

theorem Entry.ready (e : Entry z.ram 0x123ff50) (h : LoadReady w r z u) :
    Entry u.ram 0x123ff50 := by
  refine e.frame ?_ (h.frame.mono fun _ hp => .inr (.inr hp)) h.caller.header
  obtain ⟨_,setup,call⟩ := h.calls
  refine (setup.frame.mono ?_).trans (call.frame.mono ?_)
  · intro p hp
    unfold scratch Window at hp
    unfold ExecKeep ArgCopyKeep Window
    omega
  · intro p hp
    have := UserMap.count_nat r.slot
    have := (SlotInit.bounds r.slot 3 (by decide)).1
    unfold scratch Window at hp
    unfold OutsideUnmap UserMap.leaves Window
    simp only [BitVec.reduceToNat]
    omega

end Kernel.Proofs.Direct.ProcRecovery.Load
