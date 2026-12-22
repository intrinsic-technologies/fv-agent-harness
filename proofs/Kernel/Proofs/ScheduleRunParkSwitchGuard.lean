import Kernel.Proofs.NetRunProtection
import Kernel.Proofs.PrepCleanupSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {m : Ram} {t : BusCpu}

theorem parkTrapReplay (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (uni : SlotModel.Trap.InterruptReplay.Uniform e (raiseSignal (sig k) a) t)
    (eq : AgreeOutside (c6iMetalLayout.slotRange 0).contains m (raiseSignal (sig k) a).cpu.external) :
    StepResultAgreesOutside (c6iMetalLayout.slotRange 0).contains
      (Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig k) a))
      (Kernel.Proofs.Checked.Platform.step e (RunSecurity.replaceRam (raiseSignal (sig k) a) m)) ∧
    ∃ l r, retiredMemory e (raiseSignal (sig k) a) = some l ∧
      retiredMemory e (RunSecurity.replaceRam (raiseSignal (sig k) a) m) = some r ∧
      AgreeOutside (c6iMetalLayout.slotRange 0).contains l r := by
  have same := RunSecurity.replacement eq
  have sep : ∀ p, SlotModel.Trap.InterruptReplay.Region p → ¬ (c6iMetalLayout.slotRange 0).contains p := by
    intro p low hit
    have := UserState.slot_high (s := 0) hit
    have := SlotModel.Trap.Support.low low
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

theorem parkTrapGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : SlotModel.Trap.Checked w e sig k a c o) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) a)) := by
  rcases step with irq | ⟨_,ret⟩
  · have kept : Frame (SlotModel.NanoTime.outside w) a.cpu.external c.cpu.external :=
      irq.stable.mono fun _ hp => hp.1
    cases irq with
    | enter p =>
      apply NetRun.guarded_store hb atK edge (RunNmi.uniform_enter p.prepared) kept
      exact fun q v mem => .inr (perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
        (by decide) (by decide) p.trip.delivery.stores q v mem)
    | leave p =>
      apply NetRun.guarded_store hb atK edge p.toKernelTrip.uniformLeave kept
      intro q v mem
      rw [p.trip.restore.stores] at mem
      contradiction
  · obtain ⟨t,issue,svc⟩ := ret.bus
    have dest : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → SlotModel.Trap.Workspace p := by
      rw [issue.log]
      exact fun _ _ hit => issue.allowed.dest hit
    have away : ∀ p, (c6iMetalLayout.slotRange 0).contains p → ¬ SlotModel.Trap.Workspace p := by
      rintro p slot (reg | ist)
      · exact (SlotModel.NanoTime.slot_outside (w := w) hb.1 0 p slot).2 reg
      have := UserState.slot_high (s := 0) slot
      unfold SlotModel.Trap.Ist at ist
      omega
    refine ⟨⟨fun p v mem hp => away p hp (dest p v mem),?_,
      fun _ _ eq => parkTrapReplay hb atK issue.uniform eq⟩,?_⟩
    · intro d r step
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans edge)
      rw [(raised_fields (sig k) a).2.2.2.2.1]
      have frame := issue.frame
      rw [(raised_fields (sig k) a).2.2.2.2.1] at frame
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

theorem parkSwitchGuard {i : Option (Fin 16)} (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (step : Schedule.TrapSwitchCheck w e sig i k a c o) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (raiseSignal (sig k) a)) := by
  rcases step with trap | sw
  · exact parkTrapGuard hb atK edge trap
  have raised := sw.control.ready.raise (sig k)
  have rf := raised_fields (sig k) a
  have arg : (raiseSignal (sig k) a).cpu.GPR = a.cpu.GPR := congrArg View.regs (view_raise (sig k) a)
  have src : (raiseSignal (sig k) a).cpu.GPR[7] = Schedule.root i := by rw [arg,sw.src]
  have target : Schedule.Installed (raiseSignal (sig k) a).cpu.external i :=
    rf.2.2.2.2.1.symm ▸ sw.target
  have uniform := Schedule.switch_uniform (raised.cpuInput sw.control.clear)
    (rf.2.2.2.2.2.1.trans sw.pc) raised.vmx src target
  apply NetRun.guarded_store hb atK edge uniform (sw.stable.mono fun _ hp => hp.1)
  intro p v hit
  rw [sw.control.stores] at hit
  contradiction

end Kernel.Proofs.Direct.RunGuardCold
