import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.ProcessRingsRows
import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessSwitchRetryZero
import Kernel.Proofs.FamilyVectorsPollReap
import Kernel.Proofs.AssemblyPollPhase

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Checked.Execution
open RunGuardCold ProcessPipeCall
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k t : Nat} {p : Rings.Pipe}
  {J : Addr → UInt8 → Prop} {o : StepObs}

theorem countFrame {s : TraceStates}
    (fr : Frame BootRows (s t).cpu.external (s (t+1)).cpu.external) :
    Rings.count s (t+1) p = Rings.count s t p := by
  have cnt := PrepCopy.Pipe.count_nat (row p)
  have eq : (row p).val = p.val := rfl
  rw [countEq,countEq]
  apply congrArg BitVec.toNat
  refine fr.load (a := PrepCopy.Pipe.countAddr (row p)) (n := 32) ⟨by omega,by omega,?_⟩
  intro q lo hi
  refine ⟨p,?_⟩
  unfold BootRow Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem waitRows {C : Prop}
    (kept : ∀ q, BootRows q → ParkKeep q) (hw : valid w)
    (step : CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcP C e sig)) k a c o) :
    Frame BootRows a.cpu.external c.cpu.external := by
  have secure := (CodeCheck.control step).1
  have avoid : StoresAvoid BootRows e sig k a := by
    intro q v mem hq
    have keep := (kept q hq).phys
    rcases step.1.2.1 with tame | ⟨r,f⟩
    · exact tame.1.1 q v mem keep
    refine f.1.1.1 q v mem ⟨keep,?_⟩
    intro within
    unfold Direct.FamilyWait4.FreeWin at within
    rw [Direct.FamilyWait4.slot_toNat r.isLt] at within
    have := r.isLt
    have := hq.bounds
    omega
  obtain ⟨_,receipt,fr⟩ := RunService.cpu_frame secure.replays avoid
  exact fr.trans (device_frame_on secure.edge receipt secure.dma (trap_bar secure)
    fun q hq => (kept q hq).nic hw)

theorem pollRows
    (kept : ∀ q, BootRows q → ParkKeep q) (hw : valid w)
    (step : PollEdgeX J w e sig k a c o) : Frame BootRows a.cpu.external c.cpu.external := by
  rcases step with chk | chk | ⟨phase,_⟩
  · exact (trap_keep (CodeCheck.control chk).1 hw
      (fun q v mem hq => chk.1.2.1.1.1 q v mem (.inl hq))).mono kept
  · exact (trap_keep (CodeCheck.control chk).1 hw
      (fun q v mem hq => chk.1.2.1.1 q v mem (.inl hq))).mono kept
  have stable (q : Addr) (row : BootRows q) : Resume.StableByte w q := by
    have := row.bounds
    exact Inputs.stable hw (Registry.PC.Journal.kept_input (.inr (.inr ⟨by omega,by omega⟩)))
  rcases NetRun.DenialVisit.phaseSample phase with pause | ⟨_,_,hit,_⟩
  · exact pause.stable.mono stable
  exact hit.frame.mono stable

end Kernel.Proofs.Direct.ProcessPipeVisit
