import Kernel.Proofs.ScheduleRunStartupDetail
import Kernel.Proofs.ScheduleRunPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

registry_pc SlotModel.Schedule.zero_ax
registry_pc SlotModel.Schedule.fs_args
registry_pc SlotModel.Schedule.gs_args

end Kernel.Proofs.Registry.PC

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b c : PlatformState} {pc v : Addr} {gs : Bool}

structure RegisterSetup (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  data : SlotModel.DataKept b c
  keep : KeepsRegs [0,1,2] b.cpu.GPR c.cpu.GPR
  frame : Frame Inputs b.cpu.external c.cpu.external

theorem start_zero (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x2074fa) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 1 k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = 0x2074fc ∧ c.cpu.GPR[0] = 0) := by
  have cert := Registry.PC.Checked.SlotModel.Schedule.zero_ax (x := view b) ip
  apply (detailed_block (Registry.PC.followKernel (i := k) (SlotModel.kernelHandler env)
    h s cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,kept,data,y,⟨loc,ax,regs,ram⟩,mt⟩
  have mem := mt.mem
  rw [ram] at mem
  have eq : c.cpu.GPR = y.regs := mt.regs
  refine ⟨⟨hc,sc,kept,data,?_,mem⟩,mt.pc.trans loc,by rw [eq,ax]⟩
  rw [eq]
  exact regs.mono (by simp)

theorem start_args (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (site : BaseSite pc gs v) (low : v.toNat < 2^47)
    (cert : Registry.PC.Cert SlotModel.Site n (view b) (BaseArgs (view b) pc gs v)) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) n k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = pc ∧ BaseAt c gs v) := by
  apply (detailed_block (Registry.PC.followKernel (i := k) (SlotModel.kernelHandler env)
    h s cert (.refl _))).weaken
  rintro _ c ⟨hc,sc,kept,data,y,p,mt⟩
  have mem := mt.mem
  rw [p.mem] at mem
  have eq : c.cpu.GPR = y.regs := mt.regs
  exact ⟨⟨hc,sc,kept,data,eq.symm ▸ p.keep,mem⟩,mt.pc.trans p.pc,p.at_site site low mt⟩

theorem start_fs_args (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x207504) (low : b.cpu.GPR[7].toNat < 2^47) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 4 k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = 0x207512 ∧ BaseAt c false b.cpu.GPR[7]) :=
  start_args env h s (.fs _) low (Registry.PC.Checked.SlotModel.Schedule.fs_args ip)

theorem start_gs_args (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (ip : b.cpu.RIP = 0x207514) :
    Resume.PlanCost e sig (Registry.PC.protect (StartDetail w e sig)) 3 k b
      (fun _ c => RegisterSetup w e b c ∧ c.cpu.RIP = 0x20751d ∧ BaseAt c true 0) :=
  start_args env h s .gs (by decide) (Registry.PC.Checked.SlotModel.Schedule.gs_args ip)

end Kernel.Proofs.Direct.Schedule
