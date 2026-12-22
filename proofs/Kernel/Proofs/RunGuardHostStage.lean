import Kernel.Proofs.RunGuardHost
import Kernel.Proofs.KeyWipeBridgeReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions KeyHandoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat}

theorem HostPoll.timer (out : HostPoll w e sig b i x j y) :
    y.cpu.GPR[4] = 0x123fd10 ∧ y.cpu.GPR[5] = 0x123fd50 ∧
    NanoTime.mhz y.cpu.external = 2900 ∧ NanoTime.mhz y.cpu.external ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,pre⟩ := out.caller
  obtain ⟨_,_,_,_,sent⟩ := out.command
  obtain ⟨_,_,_,bell,_,_,_,_,last⟩ := sent.sent
  refine ⟨?_,?_,pre.session.mhz,pre.session.nonzero⟩
  · rw [last.regs]
    exact (bell.keep 4 (by decide) (by decide)).trans (bell.pre.sp.trans (by decide))
  · rw [last.regs]
    exact (bell.keep 5 (by decide) (by decide)).trans (bell.pre.bp.trans (by decide))

theorem HostPoll.early (out : HostPoll w e sig b i x j y) :
    Span e sig (PortCodec.KernelEarly w e sig) 0 b j y := by
  refine out.reset.early.trans (out.path.map ?_)
  intro _ _ _ _ edge chk
  have quiet := chk.1.beforeConsole edge
  exact ⟨quiet.1,⟨chk.1.run,chk.1.control,quiet.2.1⟩,chk.1.modelReplay⟩

theorem HostPoll.stage (out : HostPoll w e sig b i x j y) (hb : Booted pin w e b) :
    Span e sig (StagePrefix e sig) 0 b j y := by
  have ticks := (out.early.traced (b₀ := b) rfl covered_zero).2.2
  exact extendStage hb (resetStage hb out.reset) out.path out.ready.2.2.1
    (fun t _ hi => (ticks t (Nat.zero_le _) hi).1)
    (fun step dma bar edge => ⟨step.1.staging hb.1 dma bar edge,Clean.read step.1⟩)

end Kernel.Proofs.Direct.RunGuardCold
