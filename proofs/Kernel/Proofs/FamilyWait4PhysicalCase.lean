import Kernel.Proofs.FamilyWait4Final
import Kernel.Proofs.FamilyWait4PhysicalBody
import Kernel.Proofs.NicAdminMacTrapXK
import Kernel.Proofs.AssemblyStrongPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FamilyWait4 (Stack)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {n k : Nat}
  {b : PlatformState} {J : Addr → UInt8 → Prop} {R : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem freeKeep_away {p : Addr} (hp : FreeKeep p) (t : Fin 16) :
    ¬ Direct.FamilyWait4.FreeWin t.val p := by
  intro hw
  unfold Direct.FamilyWait4.FreeWin at hw
  rw [Direct.FamilyWait4.slot_toNat t.isLt] at hw
  have := t.isLt
  have := p.isLt
  have e1 : p = Direct.ProcessRun.fieldAddr t 688 +
      BitVec.ofNat 64 (p.toNat - (0x20d4c0 + 912 * t.val)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,Direct.ProcessRun.field_nat t (by decide),BitVec.toNat_ofNat]
    omega
  rw [e1] at hp
  exact roleFree t (off := 688) (j := p.toNat - (0x20d4c0 + 912 * t.val)) (by decide) (by omega) hp

theorem waitTicksPairedP (base : PlatformState)
    (path : Resume.PlanCost e sig
      (CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcP False e sig))) n k b R)
    (hm : restricted w b.cpu.external)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some v → v = 0)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t a c o => CodeCheck (fun _ => False) J w e sig
      (WithRx (WaitKcP False e sig)) t a c o ∧ ParkPaired w e sig base t a c o) n k b (fun l c =>
      (Span e sig (CodeCheck (fun _ => False) J w e sig (WithRx (WaitKcP False e sig))) k b l c ∧
        k + n ≤ l ∧ R l c) ∧ restricted w c.cpu.external ∧ c.cpu.CR3 = b.cpu.CR3) := by
  have carried := costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ a.cpu.CR3 = b.cpu.CR3)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = b.cpu.CR3) path.history ⟨hm,rfl⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.kept.root.trans cur.2⟩)
  exact carried.map (Q := fun t a c o => CodeCheck (fun _ => False) J w e sig
      (WithRx (WaitKcP False e sig)) t a c o ∧ ParkPaired w e sig base t a c o) fun t a _ _ _ hit =>
    ⟨hit.1,⟨⟨⟨⟨hit.1.1.1.1.priv.1,hit.1.1.1.2,hit.1.1.1.1.run,hit.2.1,.inl hit.1.1.1.1.live.uart⟩,
      trap_guard_at hit.1.1.1.1 (reads_service fun v act => root v (by
        rw [(Kept.raise a (sig t)).root,hit.2.2] at act
        exact act))⟩,
      hit.1.1.2.1.elim
        (fun t => park_step hit.1.1.1.1 hw (fun p v mem hp => t.1.1 p v mem (ParkKeep.phys hp))
          hit.1.2 t.1.2 dma nic)
        (fun ⟨r,f⟩ => freeStep hit.1.1.1.1 hw
          (fun p v mem hp => f.1.1.1 p v mem ⟨ParkKeep.phys hp.park,freeKeep_away hp r⟩)
          f.2.2 hit.1.2 f.1.1.2 dma nic)⟩,
      CodeCheck.paired hit.1⟩⟩

def WaitParkTickP (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (C : Prop) (i : Fin 16) : Check := fun t a c o =>
  CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig (WithRx (WaitKcP C e sig)) t a c o ∧
    RunGuardCold.StrongParkTick w e sig b t a c o

end Kernel.Proofs.Direct.SlotModel.SysTransition
