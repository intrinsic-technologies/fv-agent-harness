import Kernel.Proofs.NicBarNetTxTeardownSqReply
import Kernel.Proofs.NicBarNetTxTeardownAdmin
import Kernel.Proofs.NicBarNetTxMacLater
import Kernel.Proofs.SysCallAdminDestroyKeep
import Kernel.Proofs.SysCallAdminAtMatch
import Kernel.Proofs.SysCallAdminDestroyCut
import Kernel.Proofs.SysCallTxCompleteReady
import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.RunGuardPhysicalTeardownSplit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant PassiveBytes AdminCut VisitBacking)
open Direct.RunGuardPhysicalTeardown (SentState Before After)
open Direct.SlotModel.NetRun.Admin.X.Low (AdminTickS AdminSplitSq)
open Direct.SlotModel.NetRun.Admin (AdminDone)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {j k l t p : Nat} {f : ByteArray}

structure AfterSq (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) (l : Nat) (y : PlatformState)
    (fin : Nat) (d : PlatformState) : Prop where
  done : AdminDone w e sig b .sq y l fin d
  split : ∃ r, AdminCut w e sig b .sq r [] l y ∧ AdminSplitSq w e sig b .sq r [] 11 l y fin d
  before : Before w e sig b l y
  ordered : DmaRun.Ordered y.nic.dev
  live : LiveCall w e sig b j fin d
  sent : SentState w e sig b fin d
  off : Tx.nicOffline FsRun.lm d
  ticks : Span e sig (Tick w e sig) k c fin d
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) fin d
  keptA : Kept a d
  dataA : DataKept a d
  reply : Frame ReplyBytes a.cpu.external d.cpu.external
  stack : Frame (Window 0x123fed8 72) c.cpu.external d.cpu.external
  bp : memLoad d.cpu.external 0x123fed0 64 = (view c).regs[5]
  back : VisitBacking d
  rbp : (view d).regs[5] = 0x123fed0

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
