import Kernel.Proofs.FamilyExecPreHandoff
import Kernel.Proofs.FamilyForkPeers
import Kernel.Proofs.FamilyForkExhaustedPost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall OutsideS ScratchAway)
open SlotModel.ProcessRun.ExecPre (ExecPreTick ExecPreCut ExecPreScratch)
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b y : PlatformState}
  {k n l : Nat} {i : Fin 16} {ip : Addr}

structure CommitEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (y : PlatformState) :
    Prop where
  route : ∃ k' a, Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a ∧
    AtDispatchEntry w e sig b k i ip k' a ∧ Span e sig (ExecPreTick w e sig) k' a l y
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
  frame : Frame (fun q => Inputs q ∧ OutsideCall i q ∧ ¬ ExecPreScratch q)
    (traceWith e sig b k).cpu.external y.cpu.external
  caller : BlockFrame.Mutator (traceWith e sig b) i l
  excluded : ∀ f : Fin 32, ¬ ∀ u, u < l →
    Kernel.Spec.Guarantees.ProcessView.Call Kernel.Proofs.selectedKernel (traceWith e sig b) i u →
    ¬ ProcessDescriptors.Rebinds (traceWith e sig b u) f.val

omit [Kernel.Proofs.NetworkConfig] in
theorem execScratch_away : ScratchAway ExecPreScratch := by
  refine ⟨fun q lo hi hs => ?_,fun q hq hs => ?_⟩
  · unfold ExecPreScratch Window at hs
    omega
  · unfold Direct.BootPT.area at hq
    unfold ExecPreScratch Window at hs
    omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
