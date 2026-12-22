import Kernel.Proofs.ScheduleRunWaitingFrame
import Kernel.Proofs.AssemblyFamilyPlan
import Kernel.Proofs.NicAdminMacRestStep
import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.UserFaultCheckedSwitchReturn
import Kernel.Proofs.UserFaultCheckedSwitchDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

open Assembly.Slice (UserResources CheckedTick PeerFrame PeerImage PeerReply PeerStatus ParkedRetry
  Costed familyPoll)
open BootPair (VisitAt)
open SlotModel.Schedule (stateWord owner roundSlot retrySp RetryFrame switchRetry)
open SlotModel.SysTransition (slotWord RestoreRoot procWord Retry RetryControl AtRetryHandler
  AtSchedule)
open SlotModel.FaultDispatch (RetryAway RetryReturn)

structure ParkFacts (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) (flag : Bool)
    (k : Nat) (x : PlatformState) : Prop where
  boot : Booted pin w e b
  covered : CoveredPrefix e sig b k
  actual : traceWith e sig b k = x
  edges : Span e sig (RunEdge w e sig) 0 b k x
  seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3
  ready : SlotModel.Ready w e x
  back : UserRun.TrapBacked x.cpu.external
  segments : SlotModel.Trap.Segments x
  origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState x) ∨
    (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e x)
  cr3 : x.cpu.CR3 = Schedule.root (if flag then some 0 else u)
  root : RestoreRoot x.cpu.external u
  owned : owner x.cpu.external = slotWord u ∨
    (owner x.cpu.external = 0xffffffff ∧ ∃ i, u = some i ∧ stateWord x.cpu.external i = 1)
  active : ∀ i, u = some i → Transport.live ProcessRun.lm x i ∧
    (owner x.cpu.external = slotWord u → PeerReply x.cpu.external i)
  system : UserState.System x.cpu
  image : UserState.Image x.cpu.external
  off : x.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  data : UserAccess.OrdinaryData x.cpu
  prior : UserRun.Prior sig k x
  mxcsr : ∀ i, u = some i → FxState.ValidMXCSR x.cpu.MXCSR
  registered : RunService.Registration e sig b k x
  common : Assembly.Commons w e sig b k x
  resources : UserResources w x
  available : restricted w x.cpu.external
  peers : ∀ v, Transport.live ProcessRun.lm x v →
    PeerImage x.cpu.external v ∧ PeerStatus x.cpu.external v

theorem ParkFacts.ownedAfter {w e sig b u ret flag k x}
    (h : ParkFacts w e sig b u ret flag k x) (d : Ram)
    (word : owner d = owner x.cpu.external)
    (run : ∀ i, u = some i → stateWord x.cpu.external i = 1 → stateWord d i = 1) :
    owner d = slotWord u ∨
      (owner d = 0xffffffff ∧ ∃ i, u = some i ∧ stateWord d i = 1) := by
  rcases h.owned with same | ⟨empty,i,eq,active⟩
  · exact .inl (word.trans same)
  exact .inr ⟨word.trans empty,i,eq,run i eq active⟩

structure ParkEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) (idle : Bool)
    (first n : Nat) (flag : Bool) (k : Nat) (x : PlatformState) : Prop where
  facts : ParkFacts w e sig b u ret flag k x
  lt : n < 16
  cursor : RetryFrame idle first n ret (view x)
  call : Retry (roundSlot first n) (retrySp idle) (view x)
  bit : x.cpu.GPR[15].setWidth 8 = setccSpec flag
  switched : switchRetry x.cpu.external (roundSlot first n) = flag
  blocked : stateWord x.cpu.external (roundSlot first n) = 2
  image : PeerImage x.cpu.external (roundSlot first n)
  reply : PeerReply x.cpu.external (roundSlot first n)
  saved : ∃ old, ParkedRetry (roundSlot first n) old x.cpu.external

structure ParkHandler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) (idle : Bool)
    (first n : Nat) (flag : Bool) (k : Nat) (x : PlatformState)
    (j : Nat) (a : PlatformState) : Prop where
  entry : ParkEntry w e sig b u ret idle first n flag k x
  dispatch : Span e sig (Registry.PC.protect (RetryControl w e sig)) k x j a
  elapsed : k + 2 ≤ j
  atHandler : AtRetryHandler (roundSlot first n) (retrySp idle) (view x) (view a)
  kept : SlotModel.Kept x a
  data : SlotModel.DataKept x a
  caches : SlotModel.Trap.Caches x a
  outside : Frame (RetryAway (retrySp idle)) x.cpu.external a.cpu.external
  facts : ParkFacts w e sig b u ret flag j a

def ParkTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun j a c o =>
  CheckedTick w e sig b j a c o ∧ NicAdmin.Mac.RestTick w e sig b j a c o ∧
    ProcessRun.RoleStep a c ∧ Registry.PC.skip a ∧ RunService.GuardedCpu w e sig j a c o ∧
    FsRun.ChannelEdge a c

structure ParkReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) (idle flag : Bool)
    (nr : Addr) (j : Nat) (a : PlatformState) (m l : Nat) (y : PlatformState) : Prop where
  history : Span e sig (ParkTick w e sig b) j a l y
  elapsed : j + m ≤ l
  returned : RetryReturn w e (retrySp idle) a y
  facts : ParkFacts w e sig b u ret flag l y
  preserved : ∀ v, Transport.live ProcessRun.lm a v → PeerFrame v a.cpu.external y.cpu.external
  state : ∀ v, stateWord y.cpu.external v = stateWord a.cpu.external v ∨
    (nr = 24 ∧ stateWord a.cpu.external v = 3 ∧ stateWord y.cpu.external v = 0)
  channels : FsRun.SameChannels a.cpu.external y.cpu.external

structure ParkedCaller (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (x : PlatformState) : Prop where
  scan : WaitingScan w e sig b k x (some i) 0x2070b2
  atSchedule : AtSchedule (view x)
  blocked : stateWord x.cpu.external i = 2

end Kernel.Proofs.Direct.RunGuardCold
