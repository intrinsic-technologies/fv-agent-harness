import Kernel.Proofs.ChildKeepHeader
import Kernel.Proofs.ChildKeepCopy
import Kernel.Proofs.ChildKeepStores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildKeep.Wide
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.PrepCopy
open SlotModel.SysTransition (StoresAvoid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def AllRows (a : Addr) : Prop := ∃ p : Fin 16, Window (0x212960 + 4120*p.val) 4120 a
def ParkKeep (a : Addr) : Prop := SysTransition.ParkKeep a ∨ AllRows a
def PhysKeep (a : Addr) : Prop := SysTransition.PhysKeep a ∨ AllRows a

variable {p : Addr} {m n : Ram} {i : Nat} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {t : Nat} {a c : PlatformState} {o : StepObs}
  {D K : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.of_header (h : Headers p) : AllRows p := by
  obtain ⟨q,h⟩ := h
  refine ⟨q,?_⟩
  unfold Window at h ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.of_body (h : ChildKeep.AllRows p) : AllRows p := by
  obtain ⟨q,h⟩ := h
  refine ⟨q,?_⟩
  unfold ChildRow.Body Window at h
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.bounds (h : AllRows p) : 0x212960 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
  obtain ⟨q,h⟩ := h
  have := q.isLt
  unfold Window at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.phys (h : AllRows p) : PhysKeep p := .inr h
omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.phys (h : ParkKeep p) : PhysKeep p := h.imp_left SysTransition.ParkKeep.phys
omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.old (h : ChildKeep.ParkKeep p) : ParkKeep p := h.imp_right AllRows.of_body

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.headers (fr : Frame AllRows m n) : Frame Headers m n :=
  fr.mono fun _ hp => AllRows.of_header hp

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.narrow (fr : Frame AllRows m n) : Frame ChildKeep.AllRows m n :=
  fr.mono fun _ hp => AllRows.of_body hp

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.frame (fr : Frame AllRows m n) (q : Fin 16) : Frame (ChildRow.Body q) m n :=
  ChildKeep.AllRows.frame (AllRows.narrow fr) q

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.rows (fr : Frame ParkKeep m n) : Frame AllRows m n :=
  fr.mono fun _ hp => .inr hp

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.headers (fr : Frame ParkKeep m n) : Frame Headers m n :=
  AllRows.headers (ParkKeep.rows fr)

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.frame (fr : Frame ParkKeep m n) (q : Fin 16) : Frame (ChildRow.Body q) m n :=
  AllRows.frame (ParkKeep.rows fr) q

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.bounds (h : PhysKeep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases h with h | h
  · exact h.bounds
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.bounds (h : ParkKeep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9dc := by
  rcases h with h | h
  · exact h.bounds
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.nmi (h : PhysKeep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := h.bounds
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.nmi (h : ParkKeep p) : ¬ NmiFrameBytes awsInterruptProfile p := h.phys.nmi
omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.nmi (h : AllRows p) : ¬ NmiFrameBytes awsInterruptProfile p := h.phys.nmi

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.nic (hw : valid w) (h : PhysKeep p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  have := h.bounds
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.nic (hw : valid w) (h : AllRows p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := h.phys.nic hw

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.kstack (h : PhysKeep p) : ¬ StackCopy.KStack p := by
  have := h.bounds
  unfold StackCopy.KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.kstack (h : ParkKeep p) : ¬ StackCopy.KStack p := h.phys.kstack
omit [Kernel.Proofs.NetworkConfig] in
theorem AllRows.kstack (h : AllRows p) : ¬ StackCopy.KStack p := h.phys.kstack
omit [Kernel.Proofs.NetworkConfig] in
theorem park_kstack (p : Addr) (h : ParkKeep p) : ¬ StackCopy.KStack p := h.kstack
omit [Kernel.Proofs.NetworkConfig] in
theorem phys_kstack (p : Addr) (h : PhysKeep p) : ¬ StackCopy.KStack p := h.kstack

private theorem trapFrame (sub : ∀ q, K q → PhysKeep q)
    (step : SlotModel.HighCert.TrapSecure D J w e sig t a c o) (hw : valid w)
    (avoid : StoresAvoid K e sig t a) : Frame K a.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  exact fr.trans (device_frame_on step.edge ret step.dma (SysTransition.trap_bar step)
    fun q hp => (sub q hp).nic hw)

theorem ParkKeep.trap (step : SlotModel.HighCert.TrapSecure D J w e sig t a c o) (hw : valid w)
    (avoid : StoresAvoid ParkKeep e sig t a) : Frame ParkKeep a.cpu.external c.cpu.external :=
  trapFrame (fun _ h => h.phys) step hw avoid

omit [Kernel.Proofs.NetworkConfig] in
theorem word_away {base : Addr} (lo : 0x1220000 ≤ base.toNat)
    (hi : base.toNat + 8 ≤ 0x1240000) :
    ∀ i, i < 8 → ¬ PhysKeep (base + BitVec.ofNat 64 i) := by
  intro i lt hp
  apply hp.kstack
  unfold StackCopy.KStack
  rw [addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.not_pool {v : UInt8} (h : SlotModel.HighCopy.PoolLog w p v) :
    ¬ PhysKeep p := by
  intro hp
  have := hp.bounds
  unfold SlotModel.HighCopy.PoolLog at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.not_meta (lo : 0x222ae0 ≤ p.toNat) (hi : p.toNat < 0x629300) :
    ¬ PhysKeep p := by
  rintro (h | h)
  · exact SysTransition.PhysKeep.not_meta lo hi h
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.not_buffer (lo : 0x629980 ≤ p.toNat) (hi : p.toNat < 0x62a980) :
    ¬ PhysKeep p := by
  rintro (h | h)
  · exact SysTransition.PhysKeep.not_buffer lo hi h
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.not_buf (hi : i < 4096) : ¬ PhysKeep (Pipe.buf + bump i) := by
  have := Pipe.buf_nat hi
  exact PhysKeep.not_buffer (by omega) (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.not_buf (hi : i < 4096) : ¬ ParkKeep (Pipe.buf + bump i) :=
  fun hp => PhysKeep.not_buf hi hp.phys

omit [Kernel.Proofs.NetworkConfig] in
theorem PhysKeep.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : p.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ PhysKeep p := by
  rintro (h | h)
  · exact ChildKeep.PhysKeep.not_offset hj hk at_ (.inl h)
  have := h.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkKeep.not_offset {j k : Nat} (hj : j < 128) (hk : k < 8)
    (at_ : p.toNat = 0x211d60 + 24 * j + 16 + k) : ¬ ParkKeep p :=
  fun hp => PhysKeep.not_offset hj hk at_ hp.phys

end Kernel.Proofs.Direct.ChildKeep.Wide
