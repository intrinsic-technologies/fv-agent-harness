import Kernel.Proofs.FlowCertAssemblyUserGetpid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall AtDispatchEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k m j n : Nat} {b c : PlatformState} {ip sp ret : Addr} {up : Bool} {i : Fin 16}

theorem directCall (issued : IssuedCall w e sig b j i n ret)
    (single : (traceWith e sig b j).cpu.Debug_Single_Step_Trap_Detected = false)
    (tf : (traceWith e sig b j).cpu.RFLAGS.extractLsb' 8 1 = 0) :
    AtDispatchEntry w e sig b j i ret (j+1) (traceWith e sig b (j+1)) := by
  rcases issued.call.dispatch with ⟨_,ready⟩ | ⟨armed,_⟩
  · exact issued.direct ready
  · let x := traceWith e sig b j
    have clear : (fetchInput (input e (raiseSignal (sig j) x))).Debug_Single_Step_Trap_Detected =
        false := by
      apply pidMove.single
      · rcases sig j with _ | (_ | _) <;> exact single
      · have flags := (raised_fields (sig j) x).2.2.2.2.2.2.2.2.2
        exact (congrArg (fun f => BitVec.extractLsb' 8 1 f) flags).trans tf
    have impossible : false = true := clear.symm.trans armed
    contradiction

theorem firstDispatch (src : Assembly.User w e sig b k c 0) (p : Assembly.Here w e sig b k c)
    (out : Registry.Returned w e sig b up ip sp (SysTransition.sanitize 2) k c)
    (init : RunService.Unused e sig b k c ∨ ∃ h, RunService.Marked e sig b h k c)
    (b0 : userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 0)
    (b1 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 1#64).toNat 31 0)
    (b2 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 2#64).toNat 0 0)
    (b3 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 3#64).toNat 0 0)
    (b4 : userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 4#64).toNat 0 0)
    (before : RunNmi.UserPauses 0 w e sig k c m (traceWith e sig b m))
    (pauses : RunNmi.UserPauses 0 w e sig (m+1) (traceWith e sig b (m+1)) j (traceWith e sig b j))
    (issued : IssuedCall w e sig b j 0 n ret) :
    regRax (traceWith e sig b j).cpu = 31 ∧
      AtDispatchEntry w e sig b j 0 ret (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨single,tf⟩ := RunNmi.firstDebug out
  obtain ⟨load,atM,_⟩ := src.pauseSpan p init before
  have user := (RunIngress.pauseRegs pauses).2.2.symm.trans issued.call.entered.1
  have pass := load.fetchAtUser atM (before.single single) user
  have bytes := Assembly.userByteAfterPauses src.cpu before
  have x0 := (bytes _ _).mpr b0
  have x1 := (bytes _ _).mpr b1
  have x2 := (bytes _ _).mpr b2
  have x3 := (bytes _ _).mpr b3
  have x4 := (bytes _ _).mpr b4
  rw [← before.rip] at x0 x1 x2 x3 x4
  obtain ⟨_,_,_,_,number,dbg,_⟩ :=
    load.cpu.mappedPid atM pass load.system.device.boundary x0 x1 x2 x3 x4
  obtain ⟨clear,zero⟩ := dbg (before.single single) (before.tf.trans tf)
  refine ⟨?_,directCall issued (pauses.single clear) (pauses.tf.trans zero)⟩
  unfold regRax
  rw [pauses.gpr]
  exact number

end Kernel.Proofs.Direct.UserRun
