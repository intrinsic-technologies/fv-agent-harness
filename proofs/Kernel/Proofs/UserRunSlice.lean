import Kernel.Proofs.UserRunInterval
import Kernel.Proofs.UserInstrSyscall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k h n j : Nat} {b c d : PlatformState} {i : Fin 16} {o : StepObs}
  {ctx : Instruction_Context} {ip : Addr} {keep : Bool} {v : Fin 256}

omit [Kernel.Proofs.NetworkConfig] in
theorem CanFetch.syscall (pass : CanFetch e c)
    (dec : UserInstr.DecoderState (bindAt e c) i (fetchInput (input e c)))
    (op : @UserInstr.Opcode (bindAt e c) i (fetchInput (input e c)) true ctx ip 5 n j keep)
    (unlock : ctx.lock_prefix_present = false) :
    BusStep e c (callResult (input e c) j (ip + 1)) := by
  letI : Bindings := bindAt e c
  let s := fetchInput (input e c)
  have v := UserInstr.Prefix.Variant.self i s
  have hw := dec.hardware.machine.transfer (v.fixed j)
  have enter := SysTransition.decode_syscall hw (UserInstr.installed_transfer dec.syscall (v.fixed j))
    dec.hardware.cpl dec.hardware.flat (UserInstr.features hw.env _) ip ctx unlock
  have select := decodeLegacy1_run_of_opcode05 _ _ ip ctx op.legacy.1.1.2.1
    (dec.mode.after v j) (op.read s v)
  have fetch := op.ok v (select.trans (congrArg some enter))
  rw [op.clear rfl] at fetch
  exact step_normal pass.actual.1 pass.actual.2 fetch
    (SysTransition.enter_mode _ _ dec.hardware.machine.lma)

theorem AtUser.syscall (src : AtUser w sig k i c)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (pass : CanFetch e (raiseSignal (sig k) c))
    (op : @UserInstr.Opcode (bindAt e (raiseSignal (sig k) c)) i
      (fetchInput (input e (raiseSignal (sig k) c))) true ctx ip 5 n j keep)
    (unlock : ctx.lock_prefix_present = false) :
    let a := raiseSignal (sig k) c
    let t := callResult (input e a) j (ip + 1)
    let out := complete e a t
    Checked w e sig b k c i ∧ Retired w e sig k c i t ∧
      Transition w e sig b k c i out.1 out.2 ∧ Issued w e sig b k c i j (ip + 1) out.1 := by
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  have dec := (src.inputs (e := e) p.boot.2.1).1
  have bus := pass.syscall dec op unlock
  have step := src.step p fun _ => (op.syscall dec.ready dec.hardware.machine dec.syscall).path
  have ret := step.checked.attempt.retired bus
  exact ⟨step.checked,ret,step.retired bus.retire,ret.issued (n := j) (ip := ip+1) p src⟩

end Kernel.Proofs.Direct.UserRun
