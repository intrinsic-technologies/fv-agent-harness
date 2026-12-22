import Kernel.Proofs.HighCopyIngressNetRxGuardPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open scoped Kernel.Proofs.Direct.Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false
openEnaInternals

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion}

theorem RxClear.debt (clear : RxClear a.nic.dev) :
    EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k a := by
  have idle : a.nic.dev.checkedOwedTx a.nic.cfg a.cpu.external = .idle := by
    cases tail : a.nic.dev.ctrl.txTail with
    | none => simp [Ena.Device.checkedOwedTx,tail,clear.empty]
    | some t =>
      obtain ⟨q,tx,zero⟩ := clear.zero t tail
      simp [Ena.Device.checkedOwedTx,tail,tx,zero,clear.empty]
  constructor <;> simp [idle]

theorem RxBellTick.register (s : RxBellTick w e sig b h pkt live k a c o) :
    EgressRun.RegisterStep e sig k a c o := by
  cases s with
  | issue _ _ _ _ done => exact .slot done (by decide) (by decide)
  | enter _ p => exact .kernel (.inl (.enter p))
  | leave _ p => exact .kernel (.inl (.leave p))

theorem RxSite.register (hw : valid w) (s : RxSite w e sig b j k a c o) :
    EgressRun.RegisterStep e sig k a c o := by
  rcases s with pre|leaf|load|⟨_,_,_,_,_,_,filter⟩|⟨_,_,_,_,_,_,copy⟩|sq|⟨_,_,_,bell⟩
  · exact (Prefix.passive (b := b) hw pre).1.register
  · exact (rxLeafProgress hw leaf).guarded.register
  · exact load.passive.guarded.register
  · exact (filter.progress hw).guarded.register
  · exact (copy.guarded hw).register
  · apply EgressRun.RegisterStep.high sq.secure.kernel.trace
    intro p _ ring
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at ring
    unfold NicBar.ConfigBytes Window
    omega
  · exact bell.register

end Kernel.Proofs.Direct.SlotModel.NetRow
