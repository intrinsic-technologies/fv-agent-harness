import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.FamilyVmTick
import Kernel.Proofs.RunServiceCleanupLogged
import Kernel.Proofs.UserAllocRunBrkEntry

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
open Kernel.Proofs.Direct.Schedule (cell procTF)
open SlotModel.UserAlloc.Brk (allowed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a c : PlatformState}
  {j k l n : Nat} {i : Fin 16} {ip : Addr}

structure MapEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (t : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  roles : Frame Registry.roleBytes x.cpu.external y.cpu.external
  files : Frame Registry.fileBytes x.cpu.external y.cpu.external
  mxcsr : y.cpu.MXCSR = x.cpu.MXCSR
  skip : Registry.PC.skip x
  guarded : valid w → RunService.GuardedCpu w e sig t x y o
  resources : valid w → DwordCompare.Write.Resources x.cpu.external →
    DwordCompare.Write.Resources y.cpu.external
  prior : UserRun.Prior sig (t+1) y
  tables : UserRun.TableFrame x y

theorem vmResources {model : PlatformState} {t : Nat} {x y : PlatformState} {o : StepObs}
    (hw : valid w) (edge : Edge e sig t x y o) (h : VmLog w e sig model t x y o)
    (io : DwordCompare.Write.Resources x.cpu.external) :
    DwordCompare.Write.Resources y.cpu.external := by
  have path : Span e sig (FaultDispatch.CleanupStep w e sig) t x (t+1) y :=
    .snoc (.zero _ _) edge (.inl h.step.1)
  refine io.keep ((FaultDispatch.CleanupStep.stable path).mono ?_) ?_
  · intro p hp
    refine ⟨Direct.Inputs.stable hw hp.records.input,?_⟩
    have := hp.bounds
    rintro (busy | ist)
    · have := busy.bounds
      omega
    unfold Trap.Ist at ist
    omega
  · intro p _ present
    exact path.fold (fun _ a => (peek a.cpu.external p).isSome) present
      fun _ _ _ _ old edge step => SlotModel.HighCert.replayPresent edge step.replays p old

theorem vmEdge {model : PlatformState} {t : Nat} {x y : PlatformState} {o : StepObs}
    (edge : Edge e sig t x y o) (h : VmLog w e sig model t x y o) : MapEdge w e sig t x y o :=
  ⟨h.roles,h.files,h.mxcsr,h.skip,
    fun hw => RunService.GuardedCpu.cleanup hw (.inl h.step.1) (RunService.FlagSkip.ofSafe h.safe),
    fun hw io => vmResources hw edge h io,h.step.1.prior,h.step.1.descriptors⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
