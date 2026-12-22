import Kernel.Proofs.NanoTimeJournalError
import Kernel.Proofs.SysTransitionFresh

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {ip : Addr} {x y z : View} {s : TraceStates} {j : Nat}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState} {J : Addr → UInt8 → Prop}

structure Prepared (u : Fin 16) (x y : View) : Prop where
  entered : ∃ t, SysTransition.Fresh u x t ∧ Matches t y
  slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.ram y.ram

theorem Prepared.frame (h : Prepared u x y) :
    Frame (fun p => Inputs p ∧ SysTransition.OutsideCall u p) x.ram y.ram := by
  obtain ⟨t,f,m⟩ := h.entered
  exact (f.frame.mono fun _ hp => hp.2).trans (m.mem.mono fun _ hp => hp.1)

theorem Prepared.tables (h : Prepared u x y) : Frame BootPT.area x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  refine ⟨Direct.Inputs.tables hp,?_⟩
  unfold BootPT.area at hp
  unfold SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
