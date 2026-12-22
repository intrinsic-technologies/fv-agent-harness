import Kernel.Proofs.ProcessOutsideClockKeep
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutsidePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Clock
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ClockRow (ClockTick strongPark)
open SlotModel.NanoTime.Sys.ClockRow (PhysTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs}

abbrev Tick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Kernel.Proofs.OutsideClock.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow.PhysTickS
    (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig

theorem normal (hit : Tick i w e sig k a c o) :
    PhysTickS (i ≠ 0) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig k a c o :=
  ⟨⟨⟨hit.1.1.1,⟨⟨⟨hit.1.1.2.1.1.1,fun p v mem hp =>
    hit.1.1.2.1.1.2 p v mem (.inl hp)⟩,hit.1.1.2.1.2⟩,hit.1.1.2.2⟩⟩,hit.1.2⟩,hit.2⟩

theorem frame (hw : valid w) (hit : Tick i w e sig k a c o) :
    Frame SlotModel.SysSeek.ReadByte a.cpu.external c.cpu.external := by
  refine Kernel.Proofs.OutsideClock.Kernel.Proofs.Direct.NetRun.DenialVisit.ClockCall.Tick.frame
    (D := fun _ => False) (C := i ≠ 0) (J := SlotModel.UserCopy.Bulk.slotStores true i)
    (w := w) (e := e) (sig := sig) (k := k) (a := a) (c := c) (o := o)
    ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩ (fun _ hp => .inr hp) ?_
  intro p hp
  have := ScheduleProof.Wait.records hp
  unfold FsRun.Records at this
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem paired {R : Resume.Post} {m : Nat} (hw : valid w) (base : PlatformState)
    (path : Resume.PlanCost e sig (Tick i w e sig) m k a R)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i) (hm : restricted w a.cpu.external) :
    Resume.PlanCost e sig (fun t x y o => ClockTick i w e sig t x y o ∧
      RunGuardCold.StrongParkTick w e sig base t x y o ∧ Frame FsRun.Metadata
        x.cpu.external y.cpu.external) m k a R := by
  have carried := SlotModel.SysTransition.costCarry
    (X := fun t x _ _ => x.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧ BootPair.ModelReplay w e sig t x)
    (H := fun _ x => restricted w x.cpu.external ∧ x.cpu.CR3 = c6iMetalLayout.slotPml4 i) path
    ⟨hm,root⟩ (fun _ hit cur => ⟨⟨cur.2,hit.1.1.1.modelReplay cur.1⟩,
      hit.1.1.1.retain cur.1,hit.1.1.1.root.trans cur.2⟩)
  refine (carried.weaken (S := R) fun post => post.1).map ?_
  rintro t x y obs _ ⟨hit,rt,model⟩
  have clk : ClockTick i w e sig t x y obs := ⟨normal hit,rt⟩
  exact ⟨clk,strongPark hw base clk model,(frame hw hit).mono fun _ hp => .inl (.inl hp)⟩

end Kernel.Proofs.Direct.ProcessOutside.Clock
