import Kernel.Proofs.RunGuardFreshPick
import Kernel.Proofs.SysCallDup2Typed
import Kernel.Proofs.ScheduleRunResourceCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer AnswerAt
  AnswerWords GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

structure Replied (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (c : PlatformState) : Prop where
  route : ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ Span e sig (Tick w e sig b) k a l c ∧
    UserRun.TableFrame a c ∧ Frame (FreshKeep i) a.cpu.external c.cpu.external ∧
    SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    FsRun.SameChannels a.cpu.external c.cpu.external ∧
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧
    ∀ k, k < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) k)
      (SlotModel.SysTransition.trapWord (view a).regs k)
  reply : SlotModel.SysTransition.Reply i (view c)
  top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2
  state : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  memory : UserRun.UserMemory c.cpu.external
  prior : UserRun.Prior sig l c
  tables : FsRun.RuntimeTables w c.cpu.external
  io : SlotModel.DwordCompare.Write.Resources c.cpu.external
  dma : FlowCert.DmaBacked c.cpu.external

end Kernel.Proofs.Direct.RunGuardCold.Fresh
