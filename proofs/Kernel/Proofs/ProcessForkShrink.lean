import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.AssemblyQueueTails

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open DeferredTx (Retained)
open ProcessRun (lm RoleStep)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option pp.structureInstances false

-- The replay below replaces PidRun positionally, including its configuration.
def Shrinking [_config : Kernel.Proofs.NetworkConfig] (s : TraceStates) (k : Nat) : Prop :=
  ∀ d, d+1 = k → ∀ v, Transport.live lm (s (d+1)) v → Transport.live lm (s d) v

theorem Shrinking.kept {s : TraceStates} {k : Nat} (_ : Shrinking s k)
    (_ : RoleStep (s k) (s (k+1)))
    (_ : Frame (Window 0x20d1f4 4) (s k).cpu.external (s (k+1)).cpu.external)
    (survives : ∀ v, Transport.live lm (s (k+1)) v → Transport.live lm (s k) v)
    (_ : Kernel.Proofs.Direct.ProcessParent.Step s k) :
    Shrinking s (k+1) := by
  intro d eq
  obtain rfl := Nat.succ.inj eq
  exact survives

def ShrinkCut (s : TraceStates) (k : Nat) :=
  (∃ j ≤ k, (s j).cpu.CPL = 3) → Shrinking s k

structure ShrinkPhysicalTick (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  priv : a.cpu.CPL = 0
  transport : TransportTick w e sig b k a c o
  clock : ClockCut e sig b (k+1) c
  pid : Shrinking (traceWith e sig b) k → Shrinking (traceWith e sig b) (k+1)
  carry : Carry H w e sig b k a → Carry H w e sig b (k+1) c

structure ShrinkAtCut (H : Invariant) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k l : Nat) (y : PlatformState) : Prop where
  boot : Booted pin w e b
  order : k ≤ l
  actual : traceWith e sig b l = y
  covered : CoveredPrefix e sig b l
  balance : Ledger w e sig b l
  clock : ClockCut e sig b l y
  pid : ShrinkCut (traceWith e sig b) l
  held : Retained w (traceWith e sig b) (obsWith e sig b) l
  extra : (∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3) → H w e sig b l y

structure ShrinkGuardedUpdate (H : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop where
  site : PassiveSite e sig b k
  clock : Calibrated e sig b k (traceWith e sig b k) →
    Calibrated e sig b (k+1) (traceWith e sig b (k+1))
  pid : Shrinking (traceWith e sig b) k → Shrinking (traceWith e sig b) (k+1)
  extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))

end Kernel.Proofs.Direct.NetRun.DenialVisit

copy_replay Kernel.Proofs.ForkShrink [
  Kernel.Proofs.Direct.NetRun.PidRun =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.Shrinking,
  Kernel.Proofs.Direct.NetRun.PidRun.kept =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.Shrinking.kept,
  Kernel.Proofs.Direct.NetRun.PidCut =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkCut,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.mk =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.mk,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.priv =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.priv,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.transport =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.transport,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.clock =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.clock,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.pid =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.pid,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick.carry =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkPhysicalTick.carry,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.mk =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.mk,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.boot =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.boot,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.order =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.order,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.actual =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.actual,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.covered =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.covered,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.balance =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.balance,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.clock =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.clock,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.pid =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.pid,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.held =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.held,
  Kernel.Proofs.Direct.NetRun.DenialVisit.AtCut.extra =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkAtCut.extra,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.mk =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.mk,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.site =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.site,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.clock =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.clock,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.pid =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.pid,
  Kernel.Proofs.Direct.NetRun.DenialVisit.GuardedUpdate.extra =>
    Kernel.Proofs.Direct.NetRun.DenialVisit.ShrinkGuardedUpdate.extra
] in
  Kernel.Proofs.Direct.NetRun.DenialVisit.QueueTail.answer
  Kernel.Proofs.Direct.RunGuardCold.finishScanQueue
