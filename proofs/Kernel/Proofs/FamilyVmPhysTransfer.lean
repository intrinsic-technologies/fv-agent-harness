import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.ScheduleRunParkEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (Pending rax_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {v i : Fin 16} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem rax_tf (v : Fin 16) : Inside (Window (procTF v).toNat 208) (procTF v + 112) 8 := by
  have hv := v.isLt
  unfold Inside
  rw [rax_nat]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  unfold Window
  rw [procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem mode_tf (v : Fin 16) : Inside (Window (procTF v).toNat 208) (modeAddr v) 4 := by
  have hv := v.isLt
  unfold Inside
  rw [mode_nat]
  refine ⟨by omega,by omega,fun p lo hi => ?_⟩
  unfold Window
  rw [procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pendingTF (fr : Frame (Window (procTF v).toNat 208) m n) (h : Pending v m) : Pending v n :=
  ⟨(fr.load (n := 64) (rax_tf v)).trans h.1,(fr.load (n := 32) (mode_tf v)).trans h.2⟩

theorem transferTF {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b d : PlatformState} {j l : Nat}
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36)
    (atL : traceWith e sig b l = d) (priv : d.cpu.CPL = 0)
    (roles : Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external)
    (tf : ∀ v, v ≠ i → Frame (Window (procTF v).toNat 208)
      (traceWith e sig b j).cpu.external d.cpu.external) :
    Transfer (traceWith e sig b) j l := by
  rintro v (refused | ⟨wait,other⟩) _
  · exact (refused.2.2.elim (fun h => h.elim away.1 away.2.1) away.2.2).elim
  have ne : v ≠ i := by
    intro eq
    subst v
    exact other ⟨src.user.cpu.ready.slot.user.cpl,src.user.cpu.ready.slot.active⟩
  rw [atL]
  refine ⟨fun active => ?_,fun _ => ⟨(SlotModel.Kill.role_words roles v).1.trans wait.1,
    pendingTF (tf v ne) wait.2⟩⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem parkSlot0 {x y : PlatformState}
    (roles : Frame ProcessRun.RoleBytes x.cpu.external y.cpu.external)
    (saved : Frame (SlotModel.SysTransition.SavedFrame 0) x.cpu.external y.cpu.external) :
    RunGuardCold.ParkSlot 0 x y :=
  ⟨(SlotModel.Kill.role_words roles 0).1,saved⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit.Memory
