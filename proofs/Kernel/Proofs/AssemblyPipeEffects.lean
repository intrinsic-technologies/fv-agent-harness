import Kernel.Proofs.ProcessRingsParkStep
import Kernel.Proofs.AssemblyPhysicalLeaf
import Kernel.Proofs.AssemblyPhysicalSeek
import Kernel.Proofs.SysTransitionReadTrapPlan
import Kernel.Proofs.NicAdminMacWriteSteps
import Kernel.Proofs.AssemblyStrongPark
import Kernel.Proofs.SysTransitionRequest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.PipeEffects
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n k j i nr : Nat} {b a c : PlatformState} {o : StepObs} {C : Prop}
  {J : Addr → UInt8 → Prop} {D : Addr → Prop} {T : Check} {R : Resume.Post}
  {H : Invariant} {x : View} {Q : View → Prop}

theorem frame (hw : valid w) (step : HighCert.TrapSecure D J w e sig k a c o)
    (avoid : StoresAvoid PassiveBytes e sig k a) :
    Frame PassiveBytes a.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.dma (trap_bar step) ?_)
  intro p hp
  have := hp.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem ioStores (hw : valid w)
    (step : HighCert.TrapSecure D J w e sig k (traceWith e sig b k) c o)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (steppedWith e sig b k)) := by
  intro p v mem
  have miss : ¬ (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1630000) := by
    intro range
    have log := step.journal mem (fun ws => by have := ws.bounds; omega)
      (by rw [InterruptFrame.inside]; omega)
    apply nic p v log
    unfold NicMemory
    rw [nic_addr hw]
    left
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    omega
  refine ⟨fun lo hi => False.elim (miss ?_),fun lo hi => False.elim (miss ?_),
    fun lo hi => False.elim (miss ?_)⟩
  · change 0x1604000 ≤ p.toNat at lo
    change p.toNat < 0x1605000 at hi
    omega
  · change 0x1620000 ≤ p.toNat at lo
    change p.toNat < 0x1630000 at hi
    omega
  · change 0x1606000 ≤ p.toNat at lo
    change p.toNat < 0x1607000 at hi
    omega

theorem pairedRows (base : PlatformState) (path : Resume.PlanCost e sig T n k b R)
    (raw : ∀ {t a c o}, T t a c o →
      CodeCheck (fun _ => False) J w e sig (TameKcR True (NonRow ParkKeep) e sig) t a c o)
    (hm : restricted w b.cpu.external) (hw : valid w)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t x y o => T t x y o ∧ StrongParkTick w e sig base t x y o)
      n k b (fun l c => (Span e sig T k b l c ∧ k+n ≤ l ∧ R l c) ∧ restricted w c.cpu.external) := by
  have carried := costCarry (X := fun t a _ _ => BootPair.ModelReplay w e sig t a)
    (H := fun _ y => restricted w y.cpu.external) path.history hm
    (fun _ t cur => ⟨(raw t).control.1.modelReplay cur,(raw t).control.1.retain cur⟩)
  refine carried.map ?_
  rintro t a c o _ ⟨s,replay⟩
  have chk := raw s
  have step := chk.control.1
  have park := NonRow.parkStep (base := base) step hw chk.check.1.1 chk.skip chk.check.1.2 dma nic
  exact ⟨s,⟨⟨⟨⟨step.priv.1,chk.control.2,step.run,replay,.inl step.live.uart⟩,
    trap_guard_at step (chk.check.2 trivial)⟩,park.rest,park.roles,park.skip,park.cpu,park.channel⟩,
    chk.paired⟩⟩

theorem pairedPlan (base : PlatformState) (path : Resume.PlanCost e sig T n k b R)
    (raw : ∀ {t a c o}, T t a c o →
      CodeCheck (fun _ => False) J w e sig (TameKcR True (Widen ParkKeep) e sig) t a c o)
    (hm : restricted w b.cpu.external) (hw : valid w)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t x y o => T t x y o ∧ StrongParkTick w e sig base t x y o)
      n k b (fun l c => (Span e sig T k b l c ∧ k+n ≤ l ∧ R l c) ∧ restricted w c.cpu.external) := by
  refine pairedRows (J := J) base path ?_ hm hw dma nic
  intro t a c o h
  have chk := raw h
  exact ⟨⟨chk.control,⟨fun q v mem hp => chk.check.1.1 q v mem (.inl hp.1),
    chk.check.1.2⟩,chk.check.2⟩,chk.skip⟩

theorem trapRows (hw : valid w)
    (step : HighCert.TrapSecure D J w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) o)
    (avoid : StoresAvoid ParkKeep e sig k (traceWith e sig b k)) : RowsAt e sig b k :=
  RowsAt.frame ((trap_keep step hw avoid).mono fun _ hp => BootRows.park hp)
    fun _ => trap_noHead step (fun q v mem hp => avoid q v mem (BootRows.park hp))

theorem effects (hw : valid w)
    (chk : CodeCheck D J w e sig (TameKcR C (Widen ParkKeep) e sig) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (copy : Transport.receiveCopy FsRun.lm pin (traceWith e sig b) k
      (fun t => storesAt e (steppedWith e sig b t)) (CoveredPrefix e sig b))
    (access : PassiveAccess e sig b k)
    (extra : H w e sig b k (traceWith e sig b k) → H w e sig b (k+1) (traceWith e sig b (k+1))) :
    PassiveEffects H w e sig b k := by
  have fr := frame hw chk.control.1 (fun p v mem hp => chk.check.1.1 p v mem (.inr hp))
  have rows := trapRows hw chk.control.1 (fun p v mem hp => chk.check.1.1 p v mem (.inl hp))
  refine ⟨⟨copy,access,ioStores hw chk.control.1 nic,?_,rows⟩,?_,?_,?_,extra⟩
  · exact fr.mono fun _ hp => .inr (.inr (.inr hp))
  · exact fr.mono fun _ hp => .inr (.inr (.inl hp))
  · exact fr.mono fun _ hp => .inl (.inr hp)
  · exact fr.mono fun _ hp => .inr (.inl hp)

open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun
open DeferredTx (Retained)

end Kernel.Proofs.Direct.SlotModel.SysTransition.PipeEffects
