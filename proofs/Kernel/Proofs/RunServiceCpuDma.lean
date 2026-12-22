import Kernel.Proofs.DmaRunSpan
import Kernel.Proofs.NetRunLoadPlan
import Kernel.Proofs.SlotModelTrapPause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y d : PlatformState} {k j h : Nat} {o r : StepObs}
  {t : BusCpu} {i : Fin 16}

namespace CpuDma

omit [Kernel.Proofs.NetworkConfig] in
theorem user (ret : UserRun.Retired w e sig k x i t) : CpuDma e sig k x :=
  ⟨_,ret.step.ram,ret.writes.nic.mono fun _ hp => .inl hp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem noStores (log : MacLog.Replays e (raiseSignal (sig k) x))
    (none : storesAt e (raiseSignal (sig k) x) = []) : CpuDma e sig k x := by
  apply cpu_frame log
  rw [none]
  intro _ _ mem
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem enter (log : MacLog.Replays e (raiseSignal (sig k) x))
    (irq : Resume.Delivery w e sig k x d o) : CpuDma e sig k x := by
  apply cpu_frame log
  intro p v mem hp
  obtain ⟨n,hn,eq⟩ := List.mem_map.mp
    (irq.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem))
  have bound := List.mem_range.mp hn
  change BitVec.ofNat 64 (0x1208fd8 + n) = p at eq
  have lo : 0x1600000 ≤ p.toNat := hp.1
  rw [← eq,addr_nat (by omega)] at lo
  omega

theorem kernel (check : SlotModel.KernelChecked w e sig k x y o) : CpuDma e sig k x := by
  have log := check.replays
  rcases check.checked with irq | ⟨_,hit⟩
  · cases irq with
    | enter p => exact enter log p.trip.delivery
    | leave p => exact noStores log p.trip.restore.stores
  obtain ⟨_,iss,_⟩ := hit.bus
  have fr := iss.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  exact ⟨_,iss.uniform.1.ram,fr.mono fun _ hp => SlotModel.Workspace.device hit.before.world (.inl hp)⟩

theorem trap (check : SlotModel.Trap.Checked w e sig k x y o) : CpuDma e sig k x := by
  have log := check.replays
  rcases check with irq | ⟨_,hit⟩
  · cases irq with
    | enter p => exact enter log p.trip.delivery
    | leave p => exact noStores log p.trip.restore.stores
  obtain ⟨_,iss,_⟩ := hit.bus
  have fr := iss.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  exact ⟨_,iss.uniform.1.ram,fr.mono fun _ hp =>
    SlotModel.Trap.Workspace.device hit.before.world (.inl hp)⟩

theorem load (check : SlotModel.NicAdmin.LoadCheck w e sig k x y o) : CpuDma e sig k x := by
  apply cpu_frame check.replays
  intro p v mem hp
  have saved := check.stores p v mem
  rw [InterruptFrame.inside] at saved
  have lo : 0x1600000 ≤ p.toNat := hp.1
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem protect (a : CpuDma e sig k x) (priv : x.cpu.CPL = 0) (empty : o.mmioWrites = [])
    (log : MacLog.Replays e (raiseSignal (sig k) x))
    (flag : ∀ f v, (MacLog.flagAddr f,v) ∉ storesAt e (raiseSignal (sig k) x)) :
    DmaRun.Protected e sig k x y o := by
  refine ⟨⟨priv,?_⟩,?_⟩
  · rw [empty]
    intro _ mem
    contradiction
  intro t step _ _
  refine ⟨(a.bus step).mono ?_,?_⟩
  · intro p hp
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold DmaRun.InputByte at hp
    omega
  · obtain ⟨m,ret,fr⟩ := cpu_frame (D := fun p => ∃ f, p = MacLog.flagAddr f) log (by
      rintro _ v mem ⟨f,rfl⟩
      exact flag f v mem)
    rw [Option.some.inj (step.ram.symm.trans ret)]
    exact fun down => (MacLog.flag_frame fun f => fr _ ⟨f,rfl⟩).trans down

end CpuDma

end Kernel.Proofs.Direct.RunService
