import Kernel.Proofs.Registry
import Kernel.Proofs.RunSecurity

namespace Kernel.Proofs.Registry

open X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld StatesAgreeOutside)
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct Direct.RunSecurity SymbolRegions

set_option autoImplicit false

def tables := procRegions ++ fdRegions ++ ramfsInvSupport

theorem tables_below : ∀ r ∈ tables, r.start + r.size ≤ 0x629300 := by decide +kernel

theorem table_byte {r : Prelude.MemoryRegion} {j : Nat} (hr : r ∈ tables) (hj : j < r.size) :
    (BitVec.ofNat 64 (r.start + j)).toNat < 0x629300 := by
  have := tables_below r hr
  rw [addr_nat (by omega)]
  omega

theorem fd_support : fdInvSupport ⊆ tables := by
  intro r hr
  simp only [fdInvSupport, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

theorem ramfs_support : ramfsInvSupport ⊆ tables := by
  intro r hr
  exact List.mem_append_right _ hr

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {k : Nat} {t : BusCpu}

variable [Kernel.Proofs.NetworkConfig]

theorem service_tables (h : At I w e sig b k c) (step : BusStep e (raiseSignal (sig k) c) t) :
    AgreeOn tables t.external.ram (complete e (raiseSignal (sig k) c) t).1.cpu.external := by
  intro r hr j hj
  refine ((h.afterService step) _ ?_).symm
  have bound := table_byte hr hj
  unfold NicMemory
  rw [nic_addr h.boot.1]
  let p := BitVec.ofNat 64 (r.start + j)
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  dsimp only [p]
  omega

theorem user_tables {i : Fin 16} (h : At I w e sig b k c)
    (step : BusStep e (raiseSignal (sig k) c) t)
    (writes : Writes w awsInterruptProfile sig k c i t) :
    AgreeOn tables c.cpu.external (complete e (raiseSignal (sig k) c) t).1.cpu.external := by
  refine AgreeOn.trans ?_ (service_tables h step)
  intro r hr j hj
  let p := BitVec.ofNat 64 (r.start+j)
  have low : p.toNat < 0x629300 := table_byte hr hj
  have slot : ¬ (c6iMetalLayout.slotRange i).contains p := by
    intro hs
    have lower := (c6iMetalLayout_slotBounds i).1
    have upper : (c6iMetalLayout.slotRange i).base.toNat ≤ p.toNat := hs.1
    omega
  rcases writes.control with ⟨_,cpu⟩ | ⟨_,_,cpu⟩
  · exact (cpu p slot).symm
  · refine (cpu p ⟨slot, ?_, ?_⟩).symm
    · change ¬ ((0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
        (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000))
      omega
    · rintro ⟨_,_,frame⟩
      have base : 0x1208fd8 ≤ p.toNat := frame.1
      omega

end Kernel.Proofs.Registry
