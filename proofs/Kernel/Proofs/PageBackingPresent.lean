import Kernel.Proofs.BootFrames
import Kernel.Proofs.BootPTInstall
import Kernel.Proofs.Initial

namespace Kernel.Proofs.Direct.PageBacking
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {p : Addr} {m : Ram}

private theorem bounds (hp : c6iMetalLayout.pageTables.contains p) :
    0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000 := hp

private theorem higher (w : InitialWorld) (m : Ram) (r : PhysRange)
    (lo : 0x21a00000 ≤ r.base.toNat) (hi : r.base.toNat + r.size ≤ 2^64) :
    Frame c6iMetalLayout.pageTables.contains m (backing w r m) := by
  unfold backing
  apply Frame.fold
  intro i hi' acc
  apply Frame.write
  intro hp
  have := bounds hp
  rw [addr_sum _ _ (by omega)] at this
  omega

private theorem later_ranges (w : InitialWorld) (m : Ram) :
    Frame c6iMetalLayout.pageTables.contains m
      ((List.finRange 16).foldl (fun acc i => backing w (c6iMetalLayout.slotRange i) acc)
        (backing w c6iMetalLayout.ramfsPool m)) := by
  apply Frame.addList
  · intro i _ r
    obtain ⟨lo,hi,_⟩ := c6iMetalLayout_slotBounds i
    exact higher _ _ _ (by omega) (by omega)
  exact higher _ _ _ (by decide) (by decide)

private theorem backing_byte (w : InitialWorld) (m : Ram)
    (hp : c6iMetalLayout.pageTables.contains p) :
    peek (backing w c6iMetalLayout.pageTables m) p = some (w.bootHandoff.byte p) := by
  have range := bounds hp
  change peek (put m 0x1a00000 0x20000000
    (fun i => w.bootHandoff.byte (0x1a00000 + BitVec.ofNat 64 i))) p = _
  rw [peek_put _ _ _ _ _ (by decide),ite_eq_left (by omega)]
  have pos : (0x1a00000 : Addr) + BitVec.ofNat 64 (p.toNat - 0x1a00000) = p := by
    change BitVec.ofNat 64 0x1a00000 + _ = _
    rw [← BitVec.ofNat_add,Nat.add_sub_cancel' range.1]
    simp
  rw [pos]

theorem handoff_byte (hw : valid w) (hp : c6iMetalLayout.pageTables.contains p) :
    peek (handoffRam w) p = some (w.bootHandoff.byte p) := by
  unfold handoffRam
  rw [hw.1.layoutIsC6iMetal]
  exact (later_ranges w _ p hp).trans (backing_byte w _ hp)

private theorem nic_keeps (hw : valid w) {d : BootNic}
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase m = some d) :
    Frame c6iMetalLayout.pageTables.contains m d.ram := by
  have lo : w.layout.nicDma.base.toNat + w.layout.nicDma.size ≤ enaBarLo := by
    rw [hw.1.layoutIsC6iMetal]
    decide
  unfold bootNic enaConfigAt at hd
  rw [dite_eq_left ⟨hw.1.nicMmioBaseValid,lo⟩,Option.map_some] at hd
  have eq := Option.some.inj hd
  subst d
  have uart : Frame c6iMetalLayout.pageTables.contains m (zeroPhysRange Uart.page m) := by
    apply Frame.zero_range
    refine ⟨by decide,?_⟩
    intro p hp
    have := bounds hp
    left
    change p.toNat < 0xea600000
    omega
  refine uart.trans ?_
  intro p hp
  have := bounds hp
  apply Ena.initializeBar0_preserves_outside
  change ¬ (⟨w.nicMmioBase,enaBarSize⟩ : PhysRange).contains p
  rw [nic_addr hw]
  change ¬ (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000)
  omega

private theorem keep_write (a : Addr) (v : UInt8) (h : (peek m p).isSome) :
    (peek (PhysicalMemory.write m a v) p).isSome := by
  rw [peek_write]
  split
  · rfl
  · exact h

private theorem keep_words (a : Addr) (count : Nat) (f : Nat → Addr) (h : (peek m p).isSome) :
    (peek (storeWords m a count f) p).isSome := by
  induction count with
  | zero => exact h
  | succ n ih =>
    rw [storeWords_succ]
    unfold ramWriteU64 ramWriteU32 ramWriteU16
    iterate 8 apply keep_write
    exact ih

private theorem keep_tables (ts : List Table) (h : (peek m p).isSome) :
    (peek (Table.applyAll m ts) p).isSome := by
  induction ts generalizing m with
  | nil => exact h
  | cons t ts ih => exact ih (keep_words t.base t.count t.word h)

theorem paging (h : (peek m p).isSome) :
    (peek (installBootPageTables c6iMetalLayout m) p).isSome := by
  rw [BootPT.real]
  apply keep_tables
  rw [peek_zero_range _ _ _ (by decide)]
  split
  · rfl
  · exact h

variable [Kernel.Proofs.NetworkConfig]

theorem present (hb : Booted pin w e b) {p : Addr} (hp : c6iMetalLayout.pageTables.contains p) :
    (peek b.cpu.external p).isSome := by
  obtain ⟨d,hd,_,hm⟩ := (entry hb).memory
  have range := bounds hp
  rw [hm,installed,hb.1.1.layoutIsC6iMetal,payload_frame hb.1 _ p (.inl (by omega))]
  apply paging
  rw [install_frame hb.1 _ _ _ p (by unfold Kept; omega),
    loaded_frame d.ram p (by unfold inText inRO inData inBSS; omega),
    nic_keeps hb.1 hd p hp,handoff_byte hb.1 hp]
  rfl

end Kernel.Proofs.Direct.PageBacking
