import Kernel.Proofs.FlowCertAssemblyUserGetpid
import Kernel.Proofs.FlowCertAssemblyUserIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k m j n : Nat} {ip sp ret : Addr} {up : Bool}

theorem directEntry (issued : IssuedCall w e sig b j 0 n ret)
    (single : (traceWith e sig b j).cpu.Debug_Single_Step_Trap_Detected = false)
    (tf : (traceWith e sig b j).cpu.RFLAGS.extractLsb' 8 1 = 0) :
    AtDispatchEntry w e sig b j 0 ret (j+1) (traceWith e sig b (j+1)) := by
  rcases issued.call.dispatch with ⟨_,ready⟩ | ⟨pending,_⟩
  · exact issued.direct ready
  let x := traceWith e sig b j
  have first : (input e (raiseSignal (sig j) x)).Debug_Single_Step_Trap_Detected = false := by
    rcases sig j with _ | (_ | _) <;> exact single
  have clear : (input e (raiseSignal (sig j) x)).RFLAGS.extractLsb' 8 1 = 0 :=
    (congrArg (fun f => BitVec.extractLsb' 8 1 f)
      (raised_fields (sig j) x).2.2.2.2.2.2.2.2.2).trans tf
  exact False.elim (Bool.false_ne_true ((UserRun.pidMove.single _ first clear).symm.trans pending))

theorem mappedEntry (src : Assembly.User w e sig b k a 0) (p : Assembly.Here w e sig b k a)
    (out : Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k a)
    (init : RunService.Unused e sig b k a ∨ ∃ u, RunService.Marked e sig b u k a)
    (before : RunNmi.UserPauses 0 w e sig k a m (traceWith e sig b m))
    (pauses : RunNmi.UserPauses 0 w e sig (m+1) (traceWith e sig b (m+1)) j (traceWith e sig b j))
    (issued : IssuedCall w e sig b j 0 n ret)
    (b0 : userMappedByte a.cpu.external a.cpu.RIP.toNat 0xb8 0)
    (b1 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 1#64).toNat 31 0)
    (b2 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 2#64).toNat 0 0)
    (b3 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 3#64).toNat 0 0)
    (b4 : userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 4#64).toNat 0 0) :
    AtDispatchEntry w e sig b j 0 ret (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨single,tf⟩ := RunNmi.firstDebug out
  obtain ⟨atLoad,first,_⟩ := src.pauseSpan p init before
  have ring := (RunIngress.pauseRegs pauses).2.2.symm.trans issued.call.entered.1
  have pass := atLoad.fetchAtUser first (before.single single) ring
  have bytes := Assembly.userByteAfterPauses src.cpu before
  have x0 := (bytes _ _).mpr b0
  have x1 := (bytes _ _).mpr b1
  have x2 := (bytes _ _).mpr b2
  have x3 := (bytes _ _).mpr b3
  have x4 := (bytes _ _).mpr b4
  rw [← before.rip] at x0 x1 x2 x3 x4
  obtain ⟨_,_,_,_,_,dbg,_⟩ := atLoad.cpu.mappedPid first pass
    atLoad.system.device.boundary x0 x1 x2 x3 x4
  obtain ⟨clear,flag⟩ := dbg (before.single single) (before.tf.trans tf)
  exact directEntry issued (pauses.single clear) (pauses.tf.trans flag)

end Kernel.Proofs.Direct.NetRun
