import Kernel.Proofs.ColdGuardRngWriteLayout
import Kernel.Proofs.FsRunTables
import Kernel.Proofs.UserCopyRunBuffers

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c : PlatformState} {k t : Nat} {p : Addr} {m r : Ram}

def layoutByte (p : Addr) := Window 0x20d008 8 p ∨ Direct.UserMap.layoutArea p

structure Resources (m : Ram) : Prop where
  layout : ColdGuardWrite.LayoutWord m
  data : Direct.UserMap.LayoutWords m
  pool : Direct.HighCopy.PoolBacked m
  slots : ∀ i, UserRun.SlotBacked m i

theorem Resources.keep (h : Resources m) (fr : Frame layoutByte m r)
    (high : ∀ p : Addr, 2^32 ≤ p.toNat → (peek m p).isSome → (peek r p).isSome) :
    Resources r := by
  refine ⟨h.layout.frame (fr.mono fun _ => .inl),h.data.frame (fr.mono fun _ => .inr),?_,?_⟩
  · intro q hq
    exact high q hq.1 (h.pool q hq)
  intro j q hq
  exact high q (Direct.UserCopy.Bulk.slot_high hq) (h.slots j q hq)

theorem Resources.frame (h : Resources m)
    (fr : Frame (fun p => layoutByte p ∨ 2^32 ≤ p.toNat) m r) :
    Resources r := by
  refine h.keep (fr.mono fun _ => .inl) ?_
  intro q hq prior
  rw [fr q (.inr hq)]
  exact prior

theorem layoutByte.bounds (h : layoutByte p) :
    0x20d008 ≤ p.toNat ∧ p.toNat < 0x20d1a0 := by
  unfold layoutByte Direct.UserMap.layoutArea Window at h
  omega

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem highFixed (hw : valid w) (hi : 2^32 ≤ p.toNat) : Kernel.Proofs.Registry.nicFixed w p := by
  have off : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    intro hit
    have := RunSecurity.nic_bound hw hit
    omega
  refine ⟨⟨?_,fun hit => off (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩,
    off,by unfold Window; omega,by unfold Window; omega⟩
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Resources.nic (h : Resources m) (hw : valid w)
    (fr : Frame (Kernel.Proofs.Registry.nicFixed w) m r) : Resources r := by
  apply h.frame
  apply fr.mono
  rintro q (low|high)
  · have := low.bounds
    exact Kernel.Proofs.Registry.nic_fixed_below hw (by omega)
  exact highFixed hw high

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
