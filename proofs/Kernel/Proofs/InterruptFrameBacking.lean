import Kernel.Proofs.InterruptFrameMemory
import Kernel.Proofs.BootImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.InterruptFrame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open Kernel.Spec.Layout

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
variable {m n : Ram} {s : BusCpu} {p : Addr}

def Backed (m : Ram) : Prop :=
  ∀ p, NmiFrameBytes awsInterruptProfile p → (peek m p).isSome

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.frame (h : Backed m) (f : Frame (NmiFrameBytes awsInterruptProfile) m n) :
    Backed n := by
  intro p hp
  rw [f p hp]
  exact h p hp

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.service (hw : valid w) (h : Backed m)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m n) : Backed n :=
  h.frame (f.mono (fun _ hp ha =>
    off_nic hw hp (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid ha)))

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.store {u : Uart.Bus} (h : Backed u.ram) (a : Addr) {k : Nat} (v : BitVec k) :
    Backed (memStore u a v).ram :=
  fun p hp => BusMemory.store_present u a v p (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.writable [Bindings] (h : Backed s.external.ram) (a : Addr)
    (bounds : 0x1208fd8 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1209000) : DataWritable s a 8 := by
  refine ⟨?_,⟨by omega,?_⟩,?_⟩
  · rw [bus_limit]
    omega
  · intro i hi
    apply h
    rw [inside,addr_sum _ _ (by omega)]
    omega
  · change Apart BootPT.used a 8
    refine ⟨by omega,?_⟩
    intro p hp
    have ha := hp.area
    unfold BootPT.area at ha
    omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem higher (w : InitialWorld) (m : Ram) (r : PhysRange)
    (lo : 0x1209000 ≤ r.base.toNat) (hi : r.base.toNat + r.size ≤ 2^64) :
    Frame (NmiFrameBytes awsInterruptProfile) m (backing w r m) := by
  unfold backing
  apply Frame.fold
  intro i h acc
  apply Frame.write
  rw [inside,addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem later_ranges (w : InitialWorld) (m : Ram) :
    Frame (NmiFrameBytes awsInterruptProfile) m
      ((List.finRange 16).foldl (fun acc i => backing w (c6iMetalLayout.slotRange i) acc)
        (backing w c6iMetalLayout.ramfsPool
          (backing w c6iMetalLayout.pageTables (backing w c6iMetalLayout.nicDma m)))) := by
  apply Frame.addList
  · intro i _ r
    obtain ⟨lo,hi,_⟩ := c6iMetalLayout_slotBounds i
    exact higher w r _ (by omega) (by omega)
  refine Frame.trans ?_ (higher w _ _ (by decide) (by decide))
  refine Frame.trans ?_ (higher w _ _ (by decide) (by decide))
  exact higher w _ _ (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
private theorem backing_byte (w : InitialWorld) (m : Ram)
    (hp : NmiFrameBytes awsInterruptProfile p) :
    peek (backing w c6iMetalLayout.bootTables m) p = some (w.bootHandoff.byte p) := by
  have eq : backing w c6iMetalLayout.bootTables m =
      put m 0x1200000 0x400000
        (fun i => w.bootHandoff.byte (0x1200000 + BitVec.ofNat 64 i)) := rfl
  rw [inside] at hp
  rw [eq,peek_put _ _ _ _ _ (by decide),ite_eq_left (by omega)]
  have pos : (0x1200000 : Addr) + BitVec.ofNat 64 (p.toNat - 0x1200000) = p := by
    change BitVec.ofNat 64 0x1200000 + _ = _
    rw [← BitVec.ofNat_add,Nat.add_sub_cancel' (by omega : 0x1200000 ≤ p.toNat)]
    simp
  rw [pos]

omit [Kernel.Proofs.NetworkConfig] in
theorem handoff_byte (hw : valid w) (hp : NmiFrameBytes awsInterruptProfile p) :
    peek (handoffRam w) p = some (w.bootHandoff.byte p) := by
  unfold handoffRam
  rw [hw.1.layoutIsC6iMetal]
  exact (later_ranges w _ p hp).trans (backing_byte w _ hp)

omit [Kernel.Proofs.NetworkConfig] in
private theorem nic_keeps (hw : valid w) {d : BootNic}
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase m = some d) :
    Frame (NmiFrameBytes awsInterruptProfile) m d.ram := by
  have lo : w.layout.nicDma.base.toNat + w.layout.nicDma.size ≤ enaBarLo := by
    rw [hw.1.layoutIsC6iMetal]
    decide
  unfold bootNic enaConfigAt at hd
  rw [dite_eq_left ⟨hw.1.nicMmioBaseValid,lo⟩,Option.map_some] at hd
  have eq := Option.some.inj hd
  subst d
  have uart : Frame (NmiFrameBytes awsInterruptProfile) m (zeroPhysRange Uart.page m) := by
    apply Frame.zero_range
    refine ⟨by decide,?_⟩
    intro p hp
    rw [inside] at hp
    left
    change p.toNat < 0xea600000
    omega
  refine uart.trans ?_
  intro p hp
  apply Ena.initializeBar0_preserves_outside
  exact fun bar => off_nic hw hp (.inr bar)

theorem boot_byte (hb : Booted pin w e b) (hp : NmiFrameBytes awsInterruptProfile p) :
    peek b.cpu.external p = some (w.bootHandoff.byte p) := by
  obtain ⟨d,hd,_,hm⟩ := (entry hb).memory
  have range := (inside p).mp hp
  rw [hm,install_keeps hb.1 e d.ram p (by unfold Kept OutPT Outside; omega),
    loaded_frame d.ram p (by unfold inText inRO inData inBSS; omega),nic_keeps hb.1 hd p hp]
  exact handoff_byte hb.1 hp

theorem boot (hb : Booted pin w e b) : Backed b.cpu.external := by
  intro p hp
  rw [boot_byte hb hp]
  rfl

end Kernel.Proofs.Direct.InterruptFrame
