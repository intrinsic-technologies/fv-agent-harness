import Kernel.Proofs.NetRunSchedule
import Kernel.Proofs.NanoTimeSlotFrame
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.DmaRun

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {m : Ram} {t : BusCpu}

theorem kernel_gap (priv : a.cpu.CPL = 0) :
    GapIndependent e (raiseSignal (sig k) a) (c6iMetalLayout.slotRange 0).contains := by
  have zero := (raised_fields (sig k) a).2.2.2.2.2.2.1.trans priv
  intro n _ _
  constructor <;> intro gap
  all_goals
    have user := ((userGap_iff_raw _ _).mp gap).1
    change (raiseSignal (sig k) a).cpu.CPL = 3 at user
    rw [zero] at user
    contradiction

variable [Kernel.Proofs.NetworkConfig]

theorem replay_slot (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (uni : InterruptReplay.Uniform e (raiseSignal (sig k) a) t)
    (eq : AgreeOutside (c6iMetalLayout.slotRange 0).contains m (raiseSignal (sig k) a).cpu.external) :
    StepResultAgreesOutside (c6iMetalLayout.slotRange 0).contains
      (Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) a))
      (Kernel.Proofs.Checked.Platform.step e (RunSecurity.replaceRam (raiseSignal (sig k) a) m)) ∧
    ∃ l r, retiredMemory e (raiseSignal (sig k) a) = some l ∧
      retiredMemory e (RunSecurity.replaceRam (raiseSignal (sig k) a) m) = some r ∧
      AgreeOutside (c6iMetalLayout.slotRange 0).contains l r := by
  have same := RunSecurity.replacement eq
  have sep : ∀ p, InterruptReplay.Region p → ¬ (c6iMetalLayout.slotRange 0).contains p := by
    intro p low hit
    have := UserState.slot_high (s := 0) hit
    have := low.low
    omega
  obtain ⟨u,step,rel⟩ := uni.replay sep same
  have loc : RunSecurity.LocalService w e (raiseSignal (sig k) a) t.external.ram := by
    rw [← atK]
    exact DmaRun.locality_at hb sig k _
  obtain ⟨obs,agree⟩ := RunSecurity.complete_local same rel.agree
    (fun _ hp nic => RunSecurity.nic_outside_slot hb.1 nic 0 hp) loc
  refine ⟨?_,_,_,uni.1.ram,step.ram,rel.agree.ram⟩
  rw [uni.1.retire,step.retire]
  exact ⟨obs,agree⟩

theorem guarded_store (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (uni : InterruptReplay.Uniform e (raiseSignal (sig k) a) t)
    (frame : Frame (SlotModel.NanoTime.outside w) a.cpu.external c.cpu.external)
    (logs : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) →
      SlotModel.Workspace p ∨ NmiFrameBytes awsInterruptProfile p) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) a)) := by
  refine ⟨⟨?_,?_,fun _ _ eq => replay_slot hb atK uni eq⟩,?_⟩
  · intro p v mem hit
    have outside := SlotModel.NanoTime.slot_outside (w := w) hb.1 0 p hit
    exact (logs p v mem).elim outside.2 outside.1.1
  · intro d r step
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans edge)
    rw [(raised_fields (sig k) a).2.2.2.2.1]
    exact fun p hp => frame p (SlotModel.NanoTime.slot_outside (w := w) hb.1 0 p hp)
  · intro p v mem
    have away : p.toNat < 0x1600000 ∨ 0x1c10000 ≤ p.toNat := by
      rcases logs p v mem with ws | ist
      · have := SlotModel.Workspace.bounds ws
        omega
      · rw [InterruptFrame.inside] at ist
        omega
    change (0x1604000 ≤ p.toNat → p.toNat < 0x1605000 → _) ∧
      (0x1620000 ≤ p.toNat → p.toNat < 0x1630000 → _) ∧
      (0x1606000 ≤ p.toNat → p.toNat < 0x1607000 → _)
    exact ⟨fun lo hi => by omega,fun lo hi => by omega,fun lo hi => by omega⟩

theorem kernel_guard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : SlotModel.KernelChecked w e sig k a c o) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) a)) := by
  rcases step with irq | ⟨_,ret⟩
  · have kept : Frame (SlotModel.NanoTime.outside w) a.cpu.external c.cpu.external :=
      irq.stable.mono fun _ hp => hp.1
    cases irq with
    | enter p =>
      apply guarded_store hb atK edge (RunNmi.uniform_enter p.prepared) kept
      exact fun q v mem => .inr (perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
        (by decide) (by decide) p.trip.delivery.stores q v mem)
    | leave p =>
      apply guarded_store hb atK edge p.returning.uniform kept
      intro q v mem
      rw [p.trip.restore.stores] at mem
      contradiction
  · obtain ⟨_,issue,svc⟩ := ret.bus
    apply guarded_store hb atK edge issue.uniform
    · have frame := issue.frame
      rw [(raised_fields (sig k) a).2.2.2.2.1] at frame
      exact (frame.mono fun _ hp => hp.2).trans (svc.frame.mono fun _ hp => hp.1.2)
    · intro q v mem
      rw [issue.log] at mem
      exact .inl (issue.allowed.dest mem)

theorem Uncharged.quiet_tick (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (priv : a.cpu.CPL = 0) (pc : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (edge : Edge e sig k a c o) (mmio : o.mmioWrites = [])
    (kept : Frame BudgetBytes a.cpu.external c.cpu.external)
    (guard : Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
      Transport.ioStores FsRun.lm pin (traceWith e sig b) k
        (storesAt e (raiseSignal (sig k) a))) : Obligation w e sig b k := by
  have atK := h.before.state
  have now : (traceWith e sig b k).cpu.CPL ≠ 3 := by rw [atK,priv]; decide
  have inputEq : steppedWith e sig b k = raiseSignal (sig k) a :=
    congrArg (raiseSignal (sig k)) atK
  have bounds := budget_initial (c := a) hb h.budget
  have counts := budget_eq (c := a) (d := c) kept
  obtain ⟨_,atNext,obs⟩ := edge.actual atK h.before.cover
  have quiet : EgressRun.QuietTx k a c o := silent mmio
  refine ⟨fun first => (now first.1).elim,?_,?_,idle_emissions h.before.emissions,?_,
    fun user => (now user).elim,?_,fun _ => ?_⟩
  · rw [atK]; exact bounds.1
  · rw [atK]; exact bounds.2
  · intro _ atCopy
    rw [atK] at atCopy
    exact (pc atCopy).elim
  · intro _
    right; right; right
    rw [inputEq]
    exact ⟨kernel_gap priv,fun _ => guard.1⟩
  · refine ⟨?_,?_,h.before.authority hb edge quiet _,?_,?_,fun user => (now user).elim,
      fun _ => ⟨?_,?_⟩⟩
    · rw [atK,atNext]; exact Nat.le_of_eq counts.1.symm
    · rw [atK,atNext]; exact Nat.le_of_eq counts.2.symm
    · intro _ hit
      have empty : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by rw [obs]; exact quiet
      rw [empty] at hit
      contradiction
    · intro _ enter
      exact (now enter.1).elim
    · change Transport.ioStores FsRun.lm pin (traceWith e sig b) k
        (storesAt e (steppedWith e sig b k))
      rw [inputEq]
      exact guard.2
    · intro _ hit
      rw [obs,mmio] at hit
      contradiction

theorem Uncharged.kernel_tick (h : Uncharged e sig b k a) (hb : Booted pin w e b)
    (edge : Edge e sig k a c o) (step : SlotModel.KernelChecked w e sig k a c o)
    (pc : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (kept : Frame BudgetBytes a.cpu.external c.cpu.external) :
    Obligation w e sig b k ∧ Uncharged e sig b (k+1) c :=
  ⟨h.quiet_tick hb step.priv.1 pc edge step.live.quiet.2.2 kept
    (kernel_guard hb h.before.state edge step),
    (h.before.edge hb edge (silent step.live.quiet.2.2)).2,h.budget.trans kept⟩

end Kernel.Proofs.Direct.NetRun
