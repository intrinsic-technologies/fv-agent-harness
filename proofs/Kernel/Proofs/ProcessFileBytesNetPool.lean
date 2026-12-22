import Kernel.Proofs.ProcessFileBytesPlans
import Kernel.Proofs.ProcessSwitchImageNetRx
import Kernel.Proofs.ProcessOutsideService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Net
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall OutsideS)
open SlotModel.NetRow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i v : Fin 16} {j k d n : Nat} {ip p : Addr} {o : StepObs}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

abbrev PoolFrame (a c : PlatformState) :=
  Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external

theorem kernelPool (hw : valid w) (step : SlotModel.KernelChecked w e sig k a c o) :
    PoolFrame a c :=
  (SlotModel.ClockRow.checkedOutside step).mono fun _ hp => ProcessFiles.poolOutside hw hp

theorem prefixPool (hw : valid w)
    (step : SlotModel.SysTransition.Driver.Framed.Prefix w e sig k a c o) :
    PoolFrame a c := by
  rcases step with pre | reply
  · have pid : SlotModel.SysTransition.PidStep w e sig k a c o := .inl pre.1.1
    exact ProcessFiles.dispatchPool hw pid.dispatch
  exact kernelPool hw reply.1.1.1.request.kernel

theorem securePool (hw : valid w) (step : SlotModel.HighCert.KernelSecure D J w e sig k a c o)
    (avoid : ∀ p, c6iMetalLayout.ramfsPool.contains p → ∀ x, ¬ J p x) : PoolFrame a c := by
  have tr := step.kernel
  have off : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p x mem hp
    have safe := ProcessFiles.poolOutside hw hp
    exact avoid p hp x (tr.trace.journal mem safe.2 safe.1.1)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame tr.replays off
  exact fr.trans (device_frame_on tr.edge ret tr.trace.dma (SlotModel.SysTransition.trace_bar tr.trace)
    (Direct.HighCopy.PoolBacked.off_nic hw))

theorem barPool (hw : valid w) (step : NicBar.KernelChecked w e sig k a c o) :
    PoolFrame a c := by
  rcases step with irq | ⟨_,_,_,ret⟩
  · exact irq.stable.mono fun _ hp => (ProcessFiles.poolOutside hw hp).1
  exact ret.frame.mono (Direct.HighCopy.PoolBacked.off_nic hw)

theorem rxPool (hw : valid w) (hit : RxSite w e sig b j k a c o) : PoolFrame a c := by
  rcases hit with pre | leaf | load | ⟨_,_,_,_,_,_,filter⟩ |
    ⟨_,_,_,_,_,_,copy⟩ | sq | ⟨_,_,_,bell⟩
  · exact prefixPool hw pre
  · exact kernelPool hw leaf.1.1.kernel
  · exact load.stable.mono fun _ hp => (ProcessFiles.poolOutside hw hp).1
  · exact filter.stable.mono fun _ hp => (ProcessFiles.poolOutside hw hp).1
  · refine securePool hw copy.secure.1 ?_
    rintro q hp _ ⟨_,_,access,_⟩
    have inSlot := userByteAddress_in_slot access
    have bound := Nat.le_trans (c6iMetalLayout_slotBounds _).1 inSlot.1
    have hi : q.toNat < 47 * 2^30 := hp.2
    omega
  · refine securePool hw sq.secure ?_
    intro q hp _ write
    change 0x1606000 ≤ q.toNat ∧ q.toNat < 0x1607000 at write
    have lo : 0x100000000 ≤ q.toNat := hp.1
    omega
  exact barPool hw bell.kernel

end Kernel.Proofs.Direct.ProcessFileBytes.Net
