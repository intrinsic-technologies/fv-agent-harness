import Kernel.Proofs.UserFaultLeafCarry
import Kernel.Proofs.TrapLandingReplay

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.TrapLanding (Masked normalized normalize_raise)
open SlotModel.TrapLanding.Protection (LeafLand)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {t : BusCpu} {T U : Check}

theorem maskedTrapUniform (h : Masked a)
    (u : SlotModel.Trap.InterruptReplay.Uniform e (normalized a) t) :
    SlotModel.Trap.InterruptReplay.Uniform e a t := by
  refine ⟨h.bus u.1,?_⟩
  intro m st P sep same
  letI : Bindings := bindAt e a
  obtain ⟨v,hv,pair⟩ := u.2 st sep same
  exact ⟨v,(h.instruction st m).trans hv,pair⟩

variable [Kernel.Proofs.NetworkConfig]

theorem maskedTrapGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (mask : Masked a)
    (step : SlotModel.Trap.Checked w e sig k (normalized a) c o) :
    NetRun.GuardedAt e sig b k a := by
  have mz := mask.raise (sig k)
  have sameStores : storesAt e (raiseSignal (sig k) a) =
      storesAt e (raiseSignal (sig k) (normalized a)) := by
    rw [mz.stores e,normalize_raise]
  have uniN : ∀ {t}, Kernel.Proofs.Direct.InterruptReplay.Uniform e (raiseSignal (sig k) (normalized a)) t →
      Kernel.Proofs.Direct.InterruptReplay.Uniform e (raiseSignal (sig k) a) t := by
    intro t u
    rw [normalize_raise] at u
    exact mz.uniform u
  have uniT : ∀ {t}, SlotModel.Trap.InterruptReplay.Uniform e (raiseSignal (sig k) (normalized a)) t →
      SlotModel.Trap.InterruptReplay.Uniform e (raiseSignal (sig k) a) t := by
    intro t u
    rw [normalize_raise] at u
    exact maskedTrapUniform mz u
  rcases step with irq | ⟨_,ret⟩
  · have kept : Frame (SlotModel.NanoTime.outside w) a.cpu.external c.cpu.external :=
      irq.stable.mono fun _ hp => hp.1
    cases irq with
    | enter p =>
      apply NetRun.guarded_store hb atK edge (uniN (RunNmi.uniform_enter p.prepared)) kept
      intro q v mem
      rw [sameStores] at mem
      exact .inr (perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
        (by decide) (by decide) p.trip.delivery.stores q v mem)
    | leave p =>
      apply NetRun.guarded_store hb atK edge (uniN p.toKernelTrip.uniformLeave) kept
      intro q v mem
      rw [sameStores,p.trip.restore.stores] at mem
      contradiction
  · obtain ⟨t,issue,svc⟩ := ret.bus
    have dest : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → SlotModel.Trap.Workspace p := by
      rw [sameStores,issue.log]
      exact fun _ _ hit => issue.allowed.dest hit
    have away : ∀ p, (c6iMetalLayout.slotRange 0).contains p → ¬ SlotModel.Trap.Workspace p := by
      rintro p slot (reg | ist)
      · exact (SlotModel.NanoTime.slot_outside (w := w) hb.1 0 p slot).2 reg
      have := UserState.slot_high (s := 0) slot
      unfold SlotModel.Trap.Ist at ist
      omega
    refine ⟨⟨fun p v mem hp => away p hp (dest p v mem),?_,
      fun _ _ eq => parkTrapReplay hb atK (uniT issue.uniform) eq⟩,?_⟩
    · intro d r st
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (st.symm.trans edge)
      rw [(raised_fields (sig k) a).2.2.2.2.1]
      have frame := issue.frame
      rw [(raised_fields (sig k) (normalized a)).2.2.2.2.1] at frame
      intro p hp
      exact (svc.frame p (SlotModel.NanoTime.slot_outside (w := w) hb.1 0 p hp).1.2).trans
        (frame p (away p hp))
    · intro p v mem
      have awayIO : p.toNat < 0x1600000 ∨ 0x1c10000 ≤ p.toNat := by
        rcases dest p v mem with reg | ist
        · have := SlotModel.Workspace.bounds reg
          omega
        unfold SlotModel.Trap.Ist at ist
        omega
      change (0x1604000 ≤ p.toNat → p.toNat < 0x1605000 → _) ∧
        (0x1620000 ≤ p.toNat → p.toNat < 0x1630000 → _) ∧
        (0x1606000 ≤ p.toNat → p.toNat < 0x1607000 → _)
      exact ⟨fun lo _ => by omega,fun lo _ => by omega,fun lo _ => by omega⟩

theorem leafLandGuard (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (step : LeafLand w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    NetRun.GuardedAt e sig b k (traceWith e sig b k) := by
  rcases step.1.1.1.1.1 with p | ⟨mask,_,p⟩
  · exact parkTrapGuard hb rfl edge p
  · exact maskedTrapGuard hb rfl edge mask p

theorem landFacts : TickFacts w e sig b (LeafLand w e sig) where
  check hw edge step := ⟨(FaultTick.land (b := b) (landFiles step)).strong edge,
    (FaultTick.land (b := b) (landFiles step)).guarded hw⟩
  guard hb edge step := leafLandGuard hb edge step
  rx step := step.2.2.1
  rows _ step := step.2.2.2
  accounts _ step := step.2.1.mono fun _ hp => .inr (.inr hp)
  roles step := step.2.1.mono fun _ hp => .inl (.inl (.inl (.inr hp)))

theorem TickFacts.or (f : TickFacts w e sig b T) (g : TickFacts w e sig b U) :
    TickFacts w e sig b (fun k a c o => T k a c o ∨ U k a c o) where
  check hw edge step := step.elim (f.check hw edge) (g.check hw edge)
  guard hb edge step := step.elim (f.guard hb edge) (g.guard hb edge)
  rx step := step.elim f.rx g.rx
  rows hw step := step.elim (f.rows hw) (g.rows hw)
  accounts hw step := step.elim (f.accounts hw) (g.accounts hw)
  roles step := step.elim f.roles g.roles

theorem trapLeafFacts : TickFacts w e sig b (TrapLeafTick w e sig) :=
  landFacts.or dispatchFacts

end Kernel.Proofs.Direct.RunGuardCold
