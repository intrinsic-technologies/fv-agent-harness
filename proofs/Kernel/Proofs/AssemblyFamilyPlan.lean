import Kernel.Proofs.RunGuardRecurringRejectIdle
import Kernel.Proofs.AssemblyDecodeStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources PeerImage PeerStatus)

set_option autoImplicit false
set_option maxRecDepth 8192

structure WaitingState (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (u : Option (Fin 16)) (ret : Addr) : Prop where
  boot : Booted pin w e b
  covered : CoveredPrefix e sig b k
  actual : traceWith e sig b k = x
  edges : Span e sig (RunEdge w e sig) 0 b k x
  seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3
  poll : SlotModel.Schedule.IdlePoll ret (view x)
  ready : SlotModel.Ready w e x
  origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState x) ∨
    (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e x)
  cr3 : x.cpu.CR3 = Schedule.root u
  root : SlotModel.SysTransition.RestoreRoot x.cpu.external u
  owner : SlotModel.Schedule.owner x.cpu.external = SlotModel.SysTransition.slotWord u
  active : ∀ i, u = some i → Transport.live KernelLinkMap.pinned x i
  system : UserState.System x.cpu
  image : UserState.Image x.cpu.external
  off : x.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  data : UserAccess.OrdinaryData x.cpu
  prior : UserRun.Prior sig k x
  mxcsr : ∀ i, u = some i → FxState.ValidMXCSR x.cpu.MXCSR
  registered : RunService.Registration e sig b k x
  common : Assembly.Commons w e sig b k x
  resources : UserResources w x
  peers : ∀ v, Transport.live KernelLinkMap.pinned x v →
    PeerImage x.cpu.external v ∧ PeerStatus x.cpu.external v
  parked : ∀ v, SlotModel.Schedule.stateWord x.cpu.external v ≠ 1

def WaitingPoll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Resume.Post := fun k x => ∃ u ret, WaitingState w e sig b k x u ret

end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
open RunGuardCold (EmptyPoll RejectedPoll WaitingPoll)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def familyPoll : Invariant := fun w e sig b k x =>
  (EmptyPoll w e sig b k x ∨ RejectedPoll w e sig b k x) ∨ WaitingPoll w e sig b k x

def ExecClosed (i : Fin 16) (s : TraceStates) (k : Nat) : Prop :=
  Transport.procField KernelLinkMap.pinned (s k) i KernelLinkMap.pinned.procFsCapOff = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem syscallRanges (r : Nat) :
    r ≤ 1 ∨ (r = 2 ∨ r = 3 ∨ r = 30) ∨ (r = 4 ∨ 7 ≤ r ∧ r ≤ 11) ∨ (r = 5 ∨ r = 6) ∨
    (12 ≤ r ∧ r ≤ 15) ∨ (r = 16 ∨ r = 17) ∨ (18 ≤ r ∧ r ≤ 20) ∨ r = 21 ∨
    r = 22 ∨ r = 23 ∨ (24 ≤ r ∧ r ≤ 26) ∨ (27 ≤ r ∧ r ≤ 29) ∨ r = 31 ∨
    (r = 32 ∨ r = 33) ∨ ((r = 34 ∨ r = 35) ∨ r = 36) ∨ 37 ≤ r := by
  omega

end Kernel.Proofs.Direct.Assembly.Slice
