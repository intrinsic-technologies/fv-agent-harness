import Kernel.Proofs.ScheduleRunNext
import Kernel.Proofs.RunServiceManaged

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c : PlatformState} {i : Fin 16} {k l h : Nat}
variable {x y z : View} {p : Addr}

def OutsideScan (p : Addr) : Prop := Inputs p ∧ ¬ Window 0x123fee0 104 p

theorem OutsideScan.driver (hp : RunService.DriverWord p) : OutsideScan p := by
  have := hp.range
  exact ⟨hp.input,by unfold Window; omega⟩

theorem OutsideScan.held (hp : HeldBytes i p) : OutsideScan p := by
  have := hp.offStack
  exact ⟨hp.input,by unfold Window; omega⟩

theorem scan_frame (call : Pick x y) (done : Picked i y z) : Frame OutsideScan x.ram z.ram := by
  have before : Frame OutsideScan x.ram y.ram := by
    rw [call.ram]
    apply (pickStack_frame x).mono
    rintro _ ⟨_,off⟩
    unfold Window at *
    omega
  rw [done.ram]
  apply before.trans
  apply (scanStack_frame y).mono
  rintro _ ⟨_,off⟩
  unfold Window at *
  omega

theorem scan_candidate_plan (atSched : SysTransition.AtSchedule x)
    (cur : current x.ram = (slotNum i).setWidth 32)
    (run : memLoad x.ram (fieldAddr (successor i) 688) 32 = 1) :
    Cert 38 x (fun z => NextSelection i x z ∧ Frame OutsideScan x.ram z.ram) := by
  apply Cert.bind (m := 30) (call_pick atSched.pc atSched.sp atSched.tf)
  intro y call
  have ret : memLoad y.ram 0x123ff18 64 = 0x201f43 := by
    rw [call.ram]
    exact word64_at _ _ _
  have same : current y.ram = (slotNum i).setWidth 32 := by
    rw [call.ram,← cur]
    unfold current
    exact (pickStack_frame x).load (n := 32) ⟨by decide,by decide,by
      intro a lo hi
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window
      omega⟩
  have ready := ((held_pick call (successor i)).load (n := 32)
    ((ParkedBytes.state (successor i)).mono fun _ hp => HeldBytes.ofParked hp)).trans run
  apply (pick_runnable call.pc call.sp ret same ready).weaken
  intro z done
  have fr := scan_frame call done
  refine ⟨⟨done.pc,done.sp,done.ax,done.tf.trans call.tf,?_,
    fun _ => fr.mono fun _ hp => OutsideScan.held hp⟩,fr⟩
  apply Eq.trans _ atSched.ret
  apply fr.load
  have inner : Inside Inputs 0x123ff48 8 := by direct_bounds
  refine ⟨inner.1,inner.2.1,fun a lo hi => ⟨inner.2.2 a lo hi,?_⟩⟩
  simp only [BitVec.reduceToNat] at lo
  unfold Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem next_plan_driver (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1) :
    Resume.PlanCost e sig (KernelChecked w e sig) 38 k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ NextSelection i (view b) (view c) ∧
      (∀ u, Preserved u b.cpu.external c.cpu.external) ∧
      Frame OutsideScan b.cpu.external c.cpu.external) := by
  have cert := scan_candidate_plan atSched cur run
  apply (sel.follow (k := k) (sig := sig) env cert (.refl _)
    (fun _ h => (h.1.held i).mono fun _ hp => .inl hp)).history.weaken
  rintro _ c ⟨path,_,post,keep,data,y,⟨n,f⟩,mt⟩
  have fr : Frame OutsideScan b.cpu.external c.cpu.external :=
    f.trans (mt.mem.mono fun _ hp => hp.1)
  have held (u : Fin 16) : Frame (HeldBytes u) b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => OutsideScan.held hp
  refine ⟨post,keep,data,⟨mt.pc.trans n.pc,?_,?_,?_,?_,held⟩,
    fun u => Preserved.kernel path sel.ready post.ready (held u),fr⟩
  · rw [mt.regs,n.sp]
  · rw [mt.regs,n.ax]
  · rw [mt.regs,n.tf]
  exact (mt.mem.load (n := 64) (by direct_bounds)).trans n.ret

theorem scan_managed (a : RunService.Managed e sig model h k b)
    (hb : Booted pin w e model) (cov : CoveredPrefix e sig model k)
    (path : Span e sig (KernelChecked w e sig) k b l c)
    (fr : Frame OutsideScan b.cpu.external c.cpu.external) :
    RunService.Managed e sig model h l c := by
  have keep := fr.mono (Q := RunService.DriverWord) fun _ hp => OutsideScan.driver hp
  exact a.kernel hb cov path (keep.mono fun _ hp => .inl hp)
    fun off => (MacLog.flag_frame fun f => keep _ (.inr ⟨f,rfl⟩)).trans off

end Kernel.Proofs.Direct.SlotModel.Schedule
