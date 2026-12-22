import Kernel.Proofs.SysTransitionRetryReturnSites
import Kernel.Proofs.ScheduleRunRetryRoot
import Kernel.Proofs.ScheduleRunRoundChoose

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp current RetryFrame RetryOutside
  retry_push_stack retry_push_frame carry_prior)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {idle flag : Bool} {first n : Nat} {ret : Addr} {u : Option (Fin 16)}

structure RetryRestored (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (idle : Bool) (first n : Nat) (ret : Addr) (flag : Bool) (u : Option (Fin 16))
    (l : Nat) (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  cursor : RetryFrame idle first n ret (view c)
  pc : c.cpu.RIP = 0x2085c2
  sp : c.cpu.GPR[4] = scanTop idle
  result : c.cpu.GPR[0] = b.cpu.GPR[0]
  cr3 : c.cpu.CR3 = if flag then Kernel.Proofs.Direct.Schedule.root u else b.cpu.CR3
  frame : Frame (RetryOutside idle) b.cpu.external c.cpu.external
  data : DataKept b c
  prior : UserRun.Prior sig l c

omit [Kernel.Proofs.NetworkConfig] in
theorem restore_cert (pc : (view b).pc = 0x20858a) (sp : (view b).regs[4] = scanTop idle)
    (bit : (view b).regs[15].setWidth 8 = 1) (back : RestoreRoot b.cpu.external u) :
    Registry.PC.Journal.Cert 12 (view b)
      (RestoreCall (retrySp idle) (Kernel.Proofs.Direct.Schedule.root u) (view b)) := by
  refine Registry.PC.Journal.Cert.bind (m := 10) (restore_fall pc bit) ?_
  rintro y ⟨ypc,yregs,yram⟩
  have cur : current y.ram = slotWord u := by rw [yram]; exact back.cur
  have top : y.regs[4] = scanTop idle := by rw [yregs]; exact sp
  apply (restore_load ypc top u cur).weaken
  intro z call
  refine ⟨call.pc,call.top,?_,by rw [call.result,yregs],?_,by rw [call.mem,yram]⟩
  · rw [call.src,yram]
    exact back.word
  · intro r hr away
    rw [call.keep r hr away,yregs]

end Kernel.Proofs.Direct.SlotModel.SysTransition
