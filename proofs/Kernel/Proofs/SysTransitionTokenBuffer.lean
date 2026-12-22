import Kernel.Proofs.SysTransitionTokenTrap
import Kernel.Proofs.SysTransitionTokenMapped
import Kernel.Proofs.NanoTimeSlotFrame

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n : Nat} {K : Addr → Prop} {x y z : View} {Q : View → Prop}
  {p : Addr} {m r : Ram} {dst : Addr}

/-- The requested destination range is expressed using the entry page tables. -/
def OutsideBuffer (x : View) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange 0).contains p ∧
    ¬ ∃ j < (size x.ram).toNat, userByteAddress x.ram 0 (x.regs[6].toNat+j) true p

variable [Kernel.Proofs.NetworkConfig]
variable {i j : Nat} {a b : PlatformState} {o : StepObs}

theorem physicalBuffer (hw : valid w)
    (step : HighCert.TrapSecure (fun _ => False) (Log x) w e sig i a b o) :
    Frame (OutsideBuffer x) a.cpu.external b.cpu.external := by
  have miss : StoresAvoid (OutsideBuffer x) e sig i a := by
    rintro p v hit ⟨slot,away⟩
    have stable := NanoTime.slot_outside hw 0 p slot
    obtain ⟨k,lt,addr,_⟩ := step.journal hit stable.2 stable.1.1
    exact away ⟨k,lt,addr⟩
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays miss
  exact fr.trans (device_frame_on step.edge ret step.dma (trap_bar step)
    fun _ hp nic => RunSecurity.nic_outside_slot hw nic 0 hp.1)

theorem physicalSpan (hw : valid w)
    (path : Span e sig (HighCert.TrapSecure (fun _ => False) (Log x) w e sig) i a j b) :
    Frame (OutsideBuffer x) a.cpu.external b.cpu.external :=
  path.fold (fun _ d => Frame (OutsideBuffer x) a.cpu.external d.cpu.external) (.refl _)
    fun _ _ _ _ prev _ step => prev.trans (physicalBuffer hw step)

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
