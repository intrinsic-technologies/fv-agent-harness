import Kernel.Proofs.ProcessSwitchNet
import Kernel.Proofs.ProcessRunCallReads

namespace Kernel.Proofs.Direct.ProcessSwitch.ServiceNet
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k cost : Nat} {x : Addr} {o : StepObs}
  {P : Check} {R : Resume.Post} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem beforeChange (ij : i < j) (cov : CoveredPrefix e sig b (j+1))
    (diff : peek (traceWith e sig b (j+1)).cpu.external x ≠
      peek (traceWith e sig b j).cpu.external x)
    (plan : Resume.PlanCost e sig P cost (i+1) (traceWith e sig b (i+1)) R)
    (keep : ∀ {k a c o}, P k a c o → peek c.cpu.external x = peek a.cpu.external x) :
    ∃ m a, i+1+cost ≤ m ∧ m ≤ j ∧
      Span e sig P (i+1) (traceWith e sig b (i+1)) m a ∧ R m a := by
  have early {m a} (path : Span e sig P (i+1) (traceWith e sig b (i+1)) m a) : m ≤ j := by
    apply Nat.le_of_not_lt
    intro later
    exact diff (keep ((path.traced (b₀ := b) rfl (cov.mono (by omega))).2.2 j ij later))
  rcases plan.until (k := j+1) (by omega) with ⟨m,a,path,lo,_,done⟩ | ⟨a,path⟩
  · exact ⟨m,a,lo,early path,path,done⟩
  exact (Nat.not_succ_le_self j (early path)).elim

variable [Kernel.Proofs.NetworkConfig]

theorem kernelSlot (hw : valid w) (step : SlotModel.KernelChecked w e sig k a c o)
    (v : Fin 16) : Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external :=
  (SlotModel.ClockRow.checkedOutside step).mono (SlotModel.NanoTime.slot_outside hw v)

theorem prefixSlot (hw : valid w) (pre : Prefix w e sig k a c o) (v : Fin 16) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  rcases pre with first | step
  · have pid : SlotModel.SysTransition.PidStep w e sig k a c o := .inl first.1.1
    rcases pid.dispatch with debug | kernel
    · exact SlotModel.ProcessRun.debug_slots debug v
    exact kernelSlot hw kernel v
  exact kernelSlot hw step.1.1.1.request.kernel v

theorem barSlot (hw : valid w) (step : NicBar.KernelChecked w e sig k a c o) (v : Fin 16) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  rcases step with irq | ⟨_,_,_,ret⟩
  · exact irq.stable.mono fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1
  exact ret.frame.mono fun _ hp hit => RunSecurity.nic_outside_slot hw hit v hp

theorem secureByte (hw : valid w) (step : SlotModel.HighCert.KernelSecure D J w e sig k a c o)
    {v : Fin 16} (reg : (c6iMetalLayout.slotRange v).contains x) (avoid : ∀ z, ¬ J x z) :
    peek c.cpu.external x = peek a.cpu.external x := by
  have tr := step.kernel
  have off : SlotModel.SysTransition.StoresAvoid (fun p => p = x) e sig k a := by
    intro p z mem eq
    subst p
    have safe := SlotModel.NanoTime.slot_outside hw v x reg
    exact avoid z (tr.trace.journal mem safe.2 safe.1.1)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame tr.replays off
  refine (fr.trans (device_frame_on tr.edge ret tr.trace.dma
    (SlotModel.SysTransition.trace_bar tr.trace) ?_)) x rfl
  rintro p rfl hit
  exact RunSecurity.nic_outside_slot hw hit v reg

theorem secureSlot (hw : valid w) (step : SlotModel.HighCert.KernelSecure D J w e sig k a c o)
    (v : Fin 16) (avoid : ∀ p, (c6iMetalLayout.slotRange v).contains p → ∀ z, ¬ J p z) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external :=
  fun p hp => secureByte (v := v) hw step hp (avoid p hp)

end Kernel.Proofs.Direct.ProcessSwitch.ServiceNet
