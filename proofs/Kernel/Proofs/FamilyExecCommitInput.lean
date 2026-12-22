import Kernel.Proofs.FamilyExecCommitPending
import Kernel.Proofs.FamilyExecPreRefuse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry GuardBytes)
open SlotModel.ProcessRun.ExecPre (ExecPreScratch)
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure CommitInput (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (y : PlatformState) :
    Prop where
  dispatch : ∃ k' a, AtDispatchEntry w e sig b k i ip k' a
  history : ∃ j a cost, Assembly.Here w e sig b j a ∧ 0 < cost ∧
    Span e sig (CheckedTick w e sig b) j a l y ∧ j+cost ≤ l
  seen : ∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = y
  ready : ∃ rs m, SlotModel.ProcessRun.ExecPre.Ready i rs m (view y)
  selected : Selected w e i y
  data : UserAccess.OrdinaryData y.cpu
  conditions : UserRun.Conditions w sig l y
  common : Assembly.Commons w e sig b l y
  registered : RunService.Registration e sig b l y
  resources : UserResources w y
  peers : Assembly.Slice.PeerState i y
  frame : Frame GuardBytes (traceWith e sig b k).cpu.external y.cpu.external
  peerFrame : ExecSurvivors i (traceWith e sig b k).cpu.external y.cpu.external
  caller : BlockFrame.Mutator (traceWith e sig b) i l
  excluded : ∀ f : Fin 32, ¬ ∀ u, u < l →
    Kernel.Spec.Guarantees.ProcessView.Call Kernel.Proofs.selectedKernel (traceWith e sig b) i u →
    ¬ ProcessDescriptors.Rebinds (traceWith e sig b u) f.val

omit [Kernel.Proofs.NetworkConfig] in
theorem CommitInput.frames {i : Fin 16} {m r : Ram}
    (fr : Frame (fun q => Inputs q ∧ ExecPre.outsidePre i q) m r) :
    Frame GuardBytes m r ∧ ExecSurvivors i m r := by
  refine ⟨fr.mono (fun _ hp => ⟨hp.input,ExecPre.guard_outside_pre hp i⟩),?_⟩
  intro v ne
  apply fr.mono
  intro p hp
  have apart : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have win := hp.bounds
  unfold Window at win
  refine ⟨hp.outside.1,?_,?_,execScratch_away.records p (by omega) (by omega)⟩
  · unfold SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
    rw [Direct.Schedule.procTF_nat]
    omega
  · unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
