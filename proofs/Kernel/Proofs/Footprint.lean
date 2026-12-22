import Kernel.Proofs.BootImage
import Kernel.Proofs.Direct

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {m : Ram}

def restricted (w : InitialWorld) (m : Ram) : Prop :=
  ∀ p, ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p → peek m p = none

omit [Kernel.Proofs.NetworkConfig] in
theorem restricted.frame {m' : Ram} (h : restricted w m)
    (hr : Frame (fun p => ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m m') : restricted w m' :=
  fun _ hp => (hr _ hp).trans (h _ hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem outside_bounds (hw : valid w) {p : Addr} (hp : ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    (p.toNat < 0x200000 ∨ 0x21a00000 ≤ p.toNat) ∧
    (p.toNat < 0x100000000 ∨ 47 * 2^30 ≤ p.toNat) ∧
    (∀ i : Fin 16, ¬ (w.layout.slotRange i).contains p) ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ UartMemory p := by
  have slots : ∀ i, ¬ (w.layout.slotRange i).contains p := by
    rw [hw.2.1]
    exact fun i h => hp (.inr (.inr (.inr (.inr (.inl ⟨i,h⟩)))))
  have nic : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := fun h => hp (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have uart : ¬ UartMemory p := fun h => hp (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  refine ⟨?_,?_,slots,nic,uart⟩
  · have c : ¬ (0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000) := fun h => hp (.inl h)
    have d : ¬ (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000) :=
      fun h => hp (.inr (.inl h))
    have n : ¬ (0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) := fun h => nic (.inl h)
    have t : ¬ (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000) :=
      fun h => hp (.inr (.inr (.inl h)))
    omega
  · have f : ¬ (0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30) :=
      fun h => hp (.inr (.inr (.inr (.inl h))))
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem backing_frame {r : PhysRange} (w : InitialWorld) (m : Ram)
    (h : r.base.toNat + r.size ≤ 2^64) (belongs : ∀ p, r.contains p → DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Frame (fun p => ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m (backing w r m) := by
  unfold backing
  apply Frame.fold
  intro i hi acc
  apply Frame.write
  intro hn
  apply hn
  apply belongs
  unfold PhysRange.contains
  rw [addr_sum r.base i (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem handoff_restricted (hw : valid w) : restricted w (handoffRam w) := by
  have init : restricted w {} := by
    intro p _
    change ({} : Ram)[p]? = none
    simp
  apply restricted.frame init
  unfold handoffRam
  rw [hw.2.1]
  apply Frame.addList
  · intro i _ r
    apply backing_frame w r
    · have hs := (c6iMetalLayout_slotBounds i).2.1
      change (c6iMetalLayout.slotRange i).base.toNat + (c6iMetalLayout.slotRange i).size ≤ 2^64
      omega
    · exact fun _ hp => .inr (.inr (.inr (.inr (.inl ⟨i,hp⟩))))
  refine Frame.trans ?_ (backing_frame w _ (by decide) (fun _ hp => .inr (.inr (.inr (.inl hp)))))
  refine Frame.trans ?_ (backing_frame w _ (by decide) (fun _ hp => .inr (.inr (.inl hp))))
  refine Frame.trans ?_ (backing_frame w _ (by decide) (fun _ hp => .inr (.inr (.inr (.inr (.inr (.inl (.inl hp))))))))
  refine Frame.trans ?_ (backing_frame w _ (by decide) (fun _ hp => .inr (.inl hp)))
  exact backing_frame w _ (by decide) (fun _ hp => .inl hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem uart_restricted (hw : valid w) (hr : restricted w m) :
    restricted w (zeroPhysRange Uart.page m) := by
  apply hr.frame
  apply Frame.zero_range
  refine ⟨by decide,?_⟩
  intro p hp
  have := (outside_bounds hw hp).2.2.2.2
  unfold UartMemory PhysRange.contains at this
  omega

def JournalSupported (cfg : Ena.Config) (ws : List Ena.DmaWrite) : Prop :=
  ∀ x ∈ ws, cfg.writable x.addr

omit [Kernel.Proofs.NetworkConfig] in
theorem device_restricted {cfg : Ena.Config} (hd : cfg.dma = c6iMetalLayout.nicDma)
    (hbar : cfg.mmioBase = w.nicMmioBase) (h : restricted w m) (s : Ena.Step cfg m)
    (support : JournalSupported cfg s.journal) : restricted w s.ram := by
  apply h.frame
  intro p hp
  apply s.untouched
  intro x hx eq
  have hn : cfg.writable p := eq ▸ support x hx
  unfold Ena.Config.writable Ena.Config.bar0Range at hn
  rw [hd,hbar] at hn
  exact hp (.inr (.inr (.inr (.inr (.inr (.inl hn))))))

omit [Kernel.Proofs.NetworkConfig] in
theorem nic_restricted (hw : valid w) {d : BootNic} (hr : restricted w m)
    (hdev : bootNic w.layout w.deviceMac w.nicMmioBase m = some d) :
    restricted w d.ram := by
  have h : w.layout.nicDma.base.toNat + w.layout.nicDma.size ≤ enaBarLo := by
    rw [hw.2.1]
    decide
  unfold bootNic enaConfigAt at hdev
  rw [dite_eq_left ⟨hw.1.nicMmioBaseValid,h⟩, Option.map_some] at hdev
  have eq := Option.some.inj hdev
  subst d
  exact device_restricted (congrArg LayoutConfig.nicDma hw.2.1) rfl (uart_restricted hw hr)
    (Ena.initializeBar0 _ _) (fun x hx => .inr (Ena.initializeBar0_journal_in_bar0 _ _ x hx))

theorem installed_restricted (hw : valid w) (e : PlatformEnv) (hr : restricted w m) :
    restricted w (installed w e m) := by
  apply hr.frame
  apply Frame.trans (m' := loaded m)
  · apply (loaded_frame _).mono
    intro p hp
    have := (outside_bounds hw hp).1
    unfold inText inRO inData inBSS
    omega
  · apply (install_keeps hw e m).mono
    intro p hp
    obtain ⟨hl,hh,_⟩ := outside_bounds hw hp
    unfold Kept OutPT Outside
    omega

theorem boot_restricted (hb : Booted pin w e b) : restricted w b.cpu.external := by
  obtain ⟨d,hd,_,hm⟩ := (entry hb).memory
  rw [hm]
  exact installed_restricted hb.1 e (nic_restricted hb.1 (handoff_restricted hb.1) hd)

theorem boot_footprint (hb : Booted pin w e b) (p : Addr)
    (h : (PhysicalMemory.read b.cpu.external p).isSome) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  apply Classical.byContradiction
  intro hn
  change (peek b.cpu.external p).isSome = true at h
  rw [boot_restricted hb _ hn] at h
  contradiction

end Kernel.Proofs.Direct
