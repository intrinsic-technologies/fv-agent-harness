import Kernel.Proofs.BootPairState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot (Suffix Joins)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y model : PlatformState} {u v : BusCpu} {dev : BootNic} {sig : SignalSchedule} {k : Nat}

open scoped Service
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem initialized_frame (cfg : Ena.Config) (m : Ram) :
    Frame (fun p => ¬ cfg.bar0Range.contains p) m (Ena.initializeBar0 cfg m).ram := by
  exact Ena.initializeBar0_preserves_outside cfg m

omit [Kernel.Proofs.NetworkConfig] in
theorem initialized_read (cfg : Ena.Config) (m : Ram) (p : Addr) :
    peek (Ena.initializeBar0 cfg m).ram p =
      if 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000 then
        some (Service.resetByte (p.toNat - 0xa8000000)) else peek m p := by
  split
  · rename_i inside
    have lo : cfg.mmioBase.toNat = 0xa8000000 := by rw [Service.bar_base]; rfl
    have hi : p.toNat - 0xa8000000 < Ena.barSize := by
      change p.toNat - 0xa8000000 < 0x2000
      omega
    have read := (Service.initialized cfg m).2 _ hi
    rw [lo,Nat.add_sub_of_le inside.1,BitVec.ofNat_toNat] at read
    exact read
  · rename_i off
    apply initialized_frame
    unfold Ena.Config.bar0Range
    rw [Service.bar_base]
    exact off

omit [Kernel.Proofs.NetworkConfig] in
theorem reset_read {L : LayoutConfig}
    (device : bootNic L w.deviceMac w.nicMmioBase m = some dev) (p : Addr) :
    peek dev.ram p = if 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000 then
      some (Service.resetByte (p.toNat - 0xa8000000))
    else if Uart.page.contains p then some 0 else peek m p := by
  unfold bootNic at device
  cases h : enaConfigAt w.deviceMac w.nicMmioBase L.nicDma with
  | none => rw [h] at device; contradiction
  | some cfg =>
    rw [h,Option.map_some] at device
    have eq := Option.some.inj device
    subst dev
    exact (initialized_read cfg (zeroPhysRange Uart.page m) p).trans
      (by rw [peek_zero_range _ _ _ (by decide)])

theorem installed_mmio (hw : valid w) (tail : PlatformEnv) (m : Ram) :
    Frame (MmioMemory w) m (installed w tail m) := by
  have bounds (p : Addr) (hp : MmioMemory w p) : 0xa8000000 ≤ p.toNat ∧ p.toNat < 0x100000000 := by
    unfold MmioMemory at hp
    rw [nic_addr hw] at hp
    change (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
      (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000) at hp
    omega
  apply Frame.trans (m' := loaded m)
  · apply (loaded_frame _).mono
    intro p hp
    have := bounds p hp
    unfold inText inRO inData inBSS
    omega
  · apply (install_keeps hw tail _).mono
    intro p hp
    have := bounds p hp
    unfold Kept OutPT Outside
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem reset_frame {L : LayoutConfig} (hw : valid w)
    (device : bootNic L w.deviceMac w.nicMmioBase m = some dev) :
    Frame (fun p => ¬ MmioMemory w p) m dev.ram := by
  intro p hp
  unfold MmioMemory at hp
  rw [nic_addr hw] at hp
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨ Uart.page.contains p) at hp
  rw [reset_read (w := w) device,ite_eq_right (fun bar => hp (.inl bar)),
    ite_eq_right (fun uart => hp (.inr uart))]

theorem reset_mmio (hb : Booted pin w tail model)
    (device : bootNic c6iMetalLayout w.deviceMac w.nicMmioBase m = some dev) :
    AgreeOn (MmioMemory w) dev.ram model.cpu.external := by
  obtain ⟨d,boot,_,ram⟩ := (entry hb).memory
  intro p hp
  change peek dev.ram p = peek model.cpu.external p
  rw [ram,installed_mmio hb.1 tail d.ram p hp,reset_read (w := w) device,reset_read (w := w) boot]
  unfold MmioMemory at hp
  rw [nic_addr hb.1] at hp
  change (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨ Uart.page.contains p at hp
  rcases hp with bar | uart
  · rw [ite_eq_left bar,ite_eq_left bar]
  · rw [ite_eq_left uart,ite_eq_left uart]

theorem memory_iff (hb : Booted pin w tail model)
    (device : bootNic c6iMetalLayout w.deviceMac w.nicMmioBase m = some dev) :
    AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) dev.ram model.cpu.external ↔
      AgreeOn (fun p => DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ MmioMemory w p) m model.cpu.external := by
  have frame := reset_frame hb.1 device
  constructor
  · exact fun h p hp => (frame p hp.2).symm.trans (h p hp.1)
  · intro h p hp
    by_cases io : MmioMemory w p
    · exact reset_mmio hb device p io
    · exact (frame p io).trans (h p ⟨hp,io⟩)

end Kernel.Proofs.Direct.BootPair
