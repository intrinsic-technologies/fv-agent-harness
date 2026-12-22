import Kernel.Proofs.LoaderBoundaryDma
import Kernel.Proofs.LoaderBoundaryLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {x y : View} {i : Nat} {o : StepObs} {p : Addr}
  {reg : Regs} {J : Addr → UInt8 → Prop}

theorem DmaTracked.priv (s : DmaTracked J w e sig i b c o) : b.cpu.CPL = 0 := by
  rcases s.1.1 with low | high
  · exact low.ring
  cases high with
  | issue step => exact step.ready.cpu.core.priv
  | enter h _ => exact h.cpu.core.priv
  | leave h trip => exact (Console.Pause.leave h.toReady trip).ring

omit [Kernel.Proofs.NetworkConfig] in
theorem nicRecordStable (hw : valid w) (hp : Window 0x62a9c0 48 p) : Resume.StableByte w p := by
  unfold Window at hp
  constructor
  · intro frame
    rw [InterruptFrame.inside] at frame
    omega
  · intro hit
    have nic := nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit
    unfold NicMemory at nic
    rw [nic_addr hw] at nic
    change DeviceSafe p at nic
    unfold DeviceSafe at nic
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Launch.nic (pre : Launch w a x y) : Frame (Window 0x62a9c0 48) x.ram y.ram := by
  apply pre.frame.mono
  intro p hp
  unfold Window at *
  omega

end Kernel.Proofs.Direct.LoaderBoundary
