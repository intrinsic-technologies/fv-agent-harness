import Kernel.Proofs.HighCopyIngressNetRxFilterTick
import Kernel.Proofs.MacLogState
import Kernel.Proofs.SlotModelTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b start a c : PlatformState} {j h k d : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

theorem rxFilterCoverage (hb : Booted pin w e b)
    (src : RunService.Scheduled e sig b j start) : CoveredPrefix e sig b j := by
  have outcome (x : PlatformState) (prev : List StepObs) :
      let z := (match Kernel.Proofs.Checked.Platform.step e x with
        | .next y o => (y,prev ++ [o])
        | .halted y => (y,prev)
        | .failed _ y => (y,prev)).1
      z.stepNum = x.stepNum ∨ z.stepNum = x.stepNum + 1 ∧ RetiresAt e x := by
    letI : Bindings := mkStepBindings e.staticBindings x.tsc
    unfold RetiresAt Kernel.Proofs.Checked.Platform.step
    generalize cpuStep e x = r
    rcases r with ⟨_ | (_ | ⟨_ | _,_⟩ | _),_⟩
    · exact .inl rfl
    · exact .inr ⟨rfl,_,_,rfl⟩
    all_goals exact .inl rfl
  have advance (i : Nat) :
      (traceWith e sig b (i+1)).stepNum = (traceWith e sig b i).stepNum ∨
      (traceWith e sig b (i+1)).stepNum = (traceWith e sig b i).stepNum + 1 ∧
        RetiresAt e (steppedWith e sig b i) := by
    change (runWith e sig b (i+1)).1.stepNum = (runWith e sig b i).1.stepNum ∨
      (runWith e sig b (i+1)).1.stepNum = (runWith e sig b i).1.stepNum + 1 ∧
        RetiresAt e (raiseSignal (sig i) (runWith e sig b i).1)
    rw [runWith_succ]
    generalize runWith e sig b i = r
    obtain ⟨x,prev⟩ := r
    have step := outcome (raiseSignal (sig i) x) prev
    rw [(raised_fields (sig i) x).2.2.1] at step
    exact step
  have count (i : Nat) : (traceWith e sig b i).stepNum ≤ i ∧
      ((traceWith e sig b i).stepNum = i → CoveredPrefix e sig b i) := by
    induction i with
    | zero => exact ⟨Nat.le_of_eq (entry hb).step,fun _ => covered_zero⟩
    | succ i ih =>
      obtain ⟨le,full⟩ := ih
      rcases advance i with same | ⟨inc,ret⟩
      · exact ⟨by omega,fun _ => by omega⟩
      · refine ⟨by omega,fun eq => covered_succ_iff.mpr ⟨full (by omega),?_⟩⟩
        exact fun gap => gap.not_retires ret
  exact (count j).2 (by rw [src.actual,src.index])

theorem RxFilterTick.fromUser (tick : RxFilterTick w e sig b j start h pkt live f k a c o)
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) (lo : d ≤ k)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned a) :
    d ≤ j ∧ traceWith e sig b j = start ∧ CoveredPrefix e sig b j ∧
      ¬ Tx.nicOffline KernelLinkMap.pinned start := by
  obtain ⟨reading,_,_,_,path⟩ := tick.interval
  have src := reading.scheduled
  have cov := rxFilterCoverage hb src
  refine ⟨?_,src.actual,cov,?_⟩
  · apply Nat.le_of_not_gt
    intro lt
    have steps := (path.snoc tick.checked.kernel.edge tick.checked).traced src.actual cov
    have priv := (steps.2.2 d (Nat.le_of_lt lt) (Nat.lt_succ_of_le lo)).kernel.priv.1
    exact absurd (first.1.symm.trans priv) (by decide)
  · have fr : Frame (Resume.StableByte w) start.cpu.external a.cpu.external := by
      cases tick with
      | issue cur _ _ | enter cur _ _ =>
        obtain ⟨_,_,ram,_,keep⟩ := cur.run.suffix
        rw [ram] at keep
        exact keep
      | leave cur pause _ =>
        obtain ⟨_,_,ram,_,keep⟩ := cur.run.suffix
        rw [ram] at keep
        exact keep.trans (KernelInterruption.enter pause).stable
    intro off
    apply up
    exact (MacLog.flag_frame fun u =>
      fr _ (Inputs.stable hb.1 (.inl (.inl (MacLog.flag_bss u))))).trans off

end Kernel.Proofs.Direct.SlotModel.NetRow
