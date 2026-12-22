import Kernel.Proofs.FamilyVmGrowAnswer
import Kernel.Proofs.FamilyVmBrkReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall raxCell rax_field AtSchedule)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr)
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds brkArea)
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open SlotModel.UserAlloc.Brk (allowed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip : Addr}

theorem pidTick (b : PlatformState) {t : Nat} {x y : PlatformState} {o : StepObs}
    (s : PidStep w e sig t x y o) : CheckedTick w e sig b t x y o :=
  ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tfB {s v : Fin 16} {p : Addr} (ne : v ≠ s) (hp : Window (procTF v).toNat 208 p) : BrkKeep s p := by
  have sl := s.isLt
  have vl := v.isLt
  have nv : v.val ≠ s.val := fun h => ne (Fin.ext h)
  unfold Window at hp
  rw [procTF_nat] at hp
  exact lowB (FsRun.Records.input (by unfold FsRun.Records; omega)) (by omega)
    (by unfold Window; omega) (by unfold Window; omega) (by unfold Window; omega)

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
