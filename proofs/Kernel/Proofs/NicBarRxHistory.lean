import Kernel.Proofs.NicBarRxCheck
import Kernel.Proofs.EgressRunMac
import Kernel.Proofs.EgressRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {b x y z : PlatformState} {o : StepObs}

theorem Posted.publication (h : Posted w e sig b i x j y) :
    ∃ l a obs, j = l+1 ∧
      Span e sig (fun k s t r => RxChecked w e sig k s t r ∧ r.mmioWrites = []) i x l a ∧
      Retirement w e sig 0x2091bc Reg.rxSqDb (.reg 0) l a y obs ∧
      obs.mmioWrites = [⟨Reg.rxSqDb,32⟩] := by
  obtain ⟨_,z,pre,_,result⟩ := h.doorbell
  obtain ⟨l,a,obs,idx,pauses,mt,_,_,ret⟩ := result.last
  refine ⟨l,a,obs,idx,?_,ret,?_⟩
  · exact (pre.path.map (Q := fun k s t r => RxChecked w e sig k s t r ∧ r.mmioWrites = [])
      (fun _ _ _ _ _ chk => ⟨.inl chk,chk.1.live.quiet.2.2⟩)).trans
      (pauses.map fun _ _ _ _ _ irq => ⟨.inr (.inl irq),irq.tracked.quiet.2.2⟩)
  · have val : Source.value (.reg 0) (view a) = 32 := by
      change ((view a).reg 0).setWidth 32 = 32
      rw [View.reg,mt.regs]
      change z.cpu.GPR[0].setWidth 32 = 32
      rw [pre.word]
      rfl
    rw [ret.trigger (by decide),val]
    rfl

theorem Posted.quietTx (h : Posted w e sig b i x j y) :
    Span e sig (fun k s t r => RxChecked w e sig k s t r ∧ EgressRun.QuietTx k s t r)
      i x j y := by
  obtain ⟨l,a,obs,rfl,path,ret,writes⟩ := h.publication
  refine .snoc (path.map ?_) ret.edge ⟨.inr (.inr ⟨_,_,_,ret⟩),?_⟩
  · intro _ _ _ _ _ chk
    refine ⟨chk.1,?_⟩
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [chk.2]
    rfl
  · unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [writes]
    rfl

structure RxHistory (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  tx : EgressRun.BeforeTx e sig b j y
  mac : EgressRun.Adopted w e sig b j
  flag : ramReadU32 y.cpu.external MacLog.flag = ramReadU32 x.cpu.external MacLog.flag
  steps : ∀ k, i ≤ k → k < j → MacLog.Checks w e sig b k ∧
    ∀ covered, Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w (traceWith e sig b)
      (obsWith e sig b) k covered

theorem RxHistory.next (h : RxHistory w e sig b i x j y) (hb : Booted pin w e b)
    (edge : Edge e sig j y z o) (step : RxChecked w e sig j y z o) (idle : EgressRun.QuietTx j y z o) :
    RxHistory w e sig b i x (j+1) z := by
  have actual := h.tx.state
  have cpu : RunMac.BeforeStore e (steppedWith e sig b j) := by
    change RunMac.BeforeStore e (raiseSignal (sig j) (traceWith e sig b j))
    rw [actual]
    exact step.beforeStore
  obtain ⟨checks,adopted⟩ := h.mac.step hb.1 cpu.cpu cpu.protect cpu.skip.bytes
  have dma := h.mac.history.dma
  have bar := h.mac.history.bar
  rw [actual] at dma bar
  refine ⟨(h.tx.edge hb edge idle).2,adopted,
    (step.flagAfter hb.1 dma bar edge).trans h.flag,?_⟩
  intro k lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with prev | rfl
  · exact h.steps k lo prev
  · exact ⟨checks,h.tx.authority hb edge idle⟩

end Kernel.Proofs.Direct.NicBar
