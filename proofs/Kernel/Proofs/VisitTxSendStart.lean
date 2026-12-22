import Kernel.Proofs.VisitTxSendBooked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition
open Direct.SlotModel.StackOnly.HighCert
open Direct.SlotModel.NetRun.Send (Fits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n h p : Nat} {ip : Addr}

structure Started (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (a : PlatformState) (p h k : Nat) (c : PlatformState) : Prop where
  idle : Idle w e sig b j p h k c
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) k c
  result : TxPost w e sig b h [] a (view a) k c
  frame : Frame CopyKeep a.cpu.external c.cpu.external
  fit : Fits (view a).regs[2]
  outcome : (∃ t, NetRun.Send.Exit (view a) 0xfffffffffffffff2 t ∧ Matches t (view c)) ∨
    (∃ f, Source (traceWith e sig b) j a c f ∧
      EgressRun.Filter.Settings c.cpu.external (effectiveCfg pin w.deviceMac))

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
