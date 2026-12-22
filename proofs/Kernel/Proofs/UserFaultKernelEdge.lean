import Kernel.Proofs.UserFaultKernelStep
import Kernel.Proofs.UserRunPublic
import Kernel.Proofs.UserRunMemory
import Kernel.Proofs.TrapLandingFrame

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions RunSecurity
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.structureInstances false
set_option pp.maxSteps 280

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c a : PlatformState} {i : Fin 16}

noncomputable def debugResult (e : PlatformEnv) (a : PlatformState) : BusCpu :=
  kernelDebugExit (input e a)

theorem kernel_controls (s : BusCpu) : UserInstr.Controls s (kernelDebugExit s) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,fun h => h⟩
  rw [kernel_external]
  exact (kernelFrame s).backed s.external

theorem kernel_safe (h : KernelReady (bindAt e a) i (input e a)) : Ring0StepSafe e a := by
  refine (kernel_synchronous h).2.safe ?_ (.inl rfl)
  have cs : a.cpu.CS = SysTransition.entryCS := h.cs
  rw [cs]
  rfl

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem kernel_retired (hw : valid w)
    (h : KernelReady (bindAt e (raiseSignal (sig k) c)) i (input e (raiseSignal (sig k) c))) :
    UserRun.Retired w e sig k c i (debugResult e (raiseSignal (sig k) c)) := by
  have mask : c.cpu.RFLAGS.extractLsb' 9 1 = 0#1 := by
    rw [← (raised_fields (sig k) c).2.2.2.2.2.2.2.2.2]
    exact h.dispatch.masked
  obtain ⟨pair,step⟩ := kernel_synchronous h
  exact (UserRun.of_sweep hw mask pair.outcome).retired step

theorem kernel_edge (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (h : KernelReady (bindAt e (raiseSignal (sig k) c)) i (input e (raiseSignal (sig k) c))) :
    let a := raiseSignal (sig k) c
    let next := complete e a (debugResult e a)
    RunEdge w e sig k c next.1 next.2 := by
  have hw : valid w := p.boot.1
  have r := kernel_retired hw h
  have cfg := (congrArg NicState.cfg (raised_fields (sig k) c).1).trans p.cfg
  have init := entry p.boot
  have frame := (r.preserved hw).frame.trans (device_frame_on r.step.retire r.step.ram
    (cfg.symm ▸ init.dma) (cfg.symm ▸ init.bar) (fixed_disjoint hw))
  refine ⟨fun _ => kernel_safe h,frame,r.ports,fun _ _ _ =>
    UserRun.mmio_empty hw (UserRun.bar_prefix p) r.writes,?_,
    fun _ same back _ => r.forward (UserRun.at_prefix p) (UserRun.payload_hidden hw) same back⟩
  rintro ⟨free,blocked⟩
  change (raiseSignal (sig k) c).cpu.Event_Blocked.NMI_BLOCKED = true at blocked
  rw [(raised_fields (sig k) c).2.2.2.2.2.2.2.2.1,free] at blocked
  contradiction

theorem kernel_saved (p : At I w e sig b k c)
    (r : UserRun.Retired w e sig k c i (debugResult e (raiseSignal (sig k) c))) :
    let a := raiseSignal (sig k) c
    let next := (complete e a (debugResult e a)).1
    SlotModel.TrapLanding.Saved (kernelFrame (input e a)) next.cpu.external := by
  let a := raiseSignal (sig k) c
  have cfg := (congrArg NicState.cfg (raised_fields (sig k) c).1).trans p.cfg
  have init := entry p.boot
  have f : Frame (TrapFrameBytes c6iMetalLayout) (debugResult e a).external.ram
      (complete e a (debugResult e a)).1.cpu.external :=
    device_frame_on r.step.retire r.step.ram (cfg.symm ▸ init.dma) (cfg.symm ▸ init.bar)
      (fun _ hp => UserRun.trap_off_nic p.boot.1 hp)
  rw [show (debugResult e a).external = (kernelFrame (input e a)).stores (input e a).external
    from kernel_external _] at f
  exact SlotModel.TrapLanding.saved f

theorem kernel_memory (p : At I w e sig b k c)
    (r : UserRun.Retired w e sig k c i (debugResult e (raiseSignal (sig k) c)))
    (old : UserRun.UserMemory c.cpu.external) :
    let a := raiseSignal (sig k) c
    UserRun.UserMemory (complete e a (debugResult e a)).1.cpu.external := by
  apply r.memory p old
  unfold debugResult
  rw [kernel_external]
  exact (kernelFrame (input e (raiseSignal (sig k) c))).backed (input e (raiseSignal (sig k) c)).external

end Kernel.Proofs.Direct.UserFault
