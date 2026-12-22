import Harness.Proofs.Window.Shape
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.UserRunMapped
import Kernel.Proofs.RunNmiFetch
import Harness.Proofs.ProcessSlotTransport

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable Kernel.Proofs Kernel.Proofs.Direct
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat} {p : Fin 16} {x : PlatformState}
    {home : Window.Home} {pages : Window.Present} {s : Virtual.Cpu home pages}
    {known : Nat → Bool}

theorem physicalSyscall (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (user : ProcessView.User (traceWith e sig b) k p)
    (clear : (steppedWith e sig b k).cpu.Current_Event ≠ .NMI_Event)
    (single : (traceWith e sig b k).cpu.Debug_Single_Step_Trap_Detected = false)
    (lo : userMappedByte (traceWith e sig b k).cpu.external (traceWith e sig b k).cpu.RIP.toNat 15 p)
    (hi : userMappedByte (traceWith e sig b k).cpu.external
      ((traceWith e sig b k).cpu.RIP+1).toNat 5 p) :
    ProcessView.Call pin (traceWith e sig b) p k ∧
      (traceWith e sig b (k+1)).cpu.GPR[1] = (traceWith e sig b k).cpu.RIP + 2 := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have pre := cov.mono (Nat.le_succ k)
  obtain ⟨q,h⟩ := ProcessBoundary.visit boot pre user
  change (raiseSignal (sig k) (traceWith e sig b k)).cpu.Current_Event ≠ .NMI_Event at clear
  rw [sim.state pre] at clear single lo hi
  have pass : UserRun.CanFetch e (raiseSignal (sig k) (Checked.Execution.traceWith e sig b k)) := by
    apply RunNmi.canFetch (h.user.cpu.ready.toSource.raise _)
    · intro blocked
      exact clear blocked.event
    · rcases sig k with _ | (_ | _) <;> exact single
  obtain ⟨_,_,call⟩ := h.user.cpu.mappedSyscall q pass
    ⟨h.user.cpu.ready.slot.root,h.user.current,h.user.runnable⟩ h.user.system.roles
    h.user.system.device.boundary lo hi
  unfold ProcessView.Call Kernel.Spec.Guarantees.Transport.entered
  rw [sim.state pre,sim.state cov]
  refine ⟨call.start.origin.entered,?_⟩
  rw [call.call.regs,Direct.SysTransition.savedRegs_get]
  exact BitVec.add_assoc _ 1 1

theorem mappedGuestByte (before : Agree p known s x)
    (map : WindowMapped pages p x.cpu.external) {addr : BitVec 64} {byte : UInt8}
    (value : PhysicalMemory.read s.external addr = some byte) :
    userMappedByte x.cpu.external addr.toNat byte p := by
  have live : Window.IsMapped pages addr.toNat := by
    cases eq : (Window.view home pages).vaToPa addr with
    | none => simp [PhysicalMemory.read,eq] at value
    | some pa => exact (JobChannel.Startup.Window.translates.mp eq).1
  have same := before.bytes _ live
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at same
  exact ⟨true,_,map _ live,same.symm.trans value⟩

theorem guestSyscall (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (user : ProcessView.User (traceWith e sig b) k p)
    (clear : (steppedWith e sig b k).cpu.Current_Event ≠ .NMI_Event)
    (single : (traceWith e sig b k).cpu.Debug_Single_Step_Trap_Detected = false)
    (before : Agree p known s (traceWith e sig b k))
    (map : WindowMapped pages p (traceWith e sig b k).cpu.external)
    (code : CodeAt s [15,5]) :
    ProcessView.Call pin (traceWith e sig b) p k ∧
      (traceWith e sig b (k+1)).cpu.GPR[1] = s.RIP + 2 := by
  have a := code 0 (by decide)
  have d := code 1 (by decide)
  have first : offsetBy s.RIP 0 = s.RIP := BitVec.add_zero _
  rw [first] at a
  have lo := mappedGuestByte before map a
  have hi := mappedGuestByte before map d
  rw [before.regs.rip] at lo hi ⊢
  exact physicalSyscall boot cov user clear single lo hi

end Harness.Proofs.ProcessSlotTransport
