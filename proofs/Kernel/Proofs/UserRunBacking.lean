import Kernel.Proofs.Boundary
import Kernel.Proofs.RunSecurityDma
import Kernel.Proofs.BusMemoryWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def TrapBacked (m : Ram) : Prop :=
  ∀ p, TrapFrameBytes c6iMetalLayout p → (peek m p).isSome

def SlotBacked (m : Ram) (i : Fin 16) : Prop :=
  ∀ p, (c6iMetalLayout.slotRange i).contains p → (peek m p).isSome

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
variable {m n : Ram} {p : Addr} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
private theorem backed_range (w : InitialWorld) (r : PhysRange) (m : Ram)
    (fits : r.base.toNat + r.size ≤ 2^64) (old : (peek m p).isSome ∨ r.contains p) :
    (peek (backing w r m) p).isSome := by
  have eq : backing w r m =
      put m r.base.toNat r.size (fun j => w.bootHandoff.byte (r.base + BitVec.ofNat 64 j)) := by
    unfold put
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  rw [eq,peek_put _ _ _ _ _ fits]
  split
  · rfl
  · exact old.resolve_right (by assumption)

omit [Kernel.Proofs.NetworkConfig] in
private theorem slot_fold (w : InitialWorld) (is : List (Fin 16))
    (h : (peek m p).isSome ∨ ∃ j ∈ is, (c6iMetalLayout.slotRange j).contains p) :
    (peek (is.foldl (fun acc j => backing w (c6iMetalLayout.slotRange j) acc) m) p).isSome := by
  induction is generalizing m with
  | nil => exact h.resolve_right (by simp)
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih
    have fits := (c6iMetalLayout_slotBounds j).2.1
    rcases h with old | ⟨k,mem,slot⟩
    · exact .inl (backed_range w _ _ (by omega) (.inl old))
    · rcases List.mem_cons.mp mem with rfl | rest
      · exact .inl (backed_range w _ _ (by omega) (.inr slot))
      · exact .inr ⟨k,rest,slot⟩

private def FromHandoff (p : Addr) :=
  (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) ∨
  ∃ i : Fin 16, (c6iMetalLayout.slotRange i).contains p

omit [Kernel.Proofs.NetworkConfig] in
private theorem handoff (hw : valid w) (hp : FromHandoff p) : (peek (handoffRam w) p).isSome := by
  unfold handoffRam
  rw [hw.1.layoutIsC6iMetal]
  apply slot_fold
  rcases hp with stack | ⟨i,slot⟩
  · left
    refine backed_range _ _ _ (by decide) (.inl ?_)
    refine backed_range _ _ _ (by decide) (.inl ?_)
    refine backed_range _ _ _ (by decide) (.inl ?_)
    apply backed_range _ _ _ (by decide)
    right
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega
  · exact .inr ⟨i,by simp,slot⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem outer (hp : FromHandoff p) :
    (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) ∨ 47 * 2^30 ≤ p.toNat := by
  rcases hp with stack | ⟨i,slot⟩
  · exact .inl stack
  · exact .inr (Nat.le_trans (c6iMetalLayout_slotBounds i).1 slot.1)

omit [Kernel.Proofs.NetworkConfig] in
private theorem nic_keeps (hw : valid w) {d : BootNic}
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase m = some d) :
    Frame FromHandoff m d.ram := by
  have lo : w.layout.nicDma.base.toNat + w.layout.nicDma.size ≤ enaBarLo := by
    rw [hw.1.layoutIsC6iMetal]
    decide
  unfold bootNic enaConfigAt at hd
  rw [dite_eq_left ⟨hw.1.nicMmioBaseValid,lo⟩,Option.map_some] at hd
  have eq := Option.some.inj hd
  subst d
  have uart : Frame FromHandoff m (zeroPhysRange Uart.page m) := by
    apply Frame.zero_range
    refine ⟨by decide,?_⟩
    intro p hp
    have := outer hp
    change p.toNat < 0xea600000 ∨ 0xea601000 ≤ p.toNat
    omega
  refine uart.trans ?_
  intro p hp
  apply Ena.initializeBar0_preserves_outside
  intro h
  have := outer hp
  have bounds := RunSecurity.nic_bound hw (p := p) (.inr h)
  omega

private theorem present (hb : Booted pin w e b) (hp : FromHandoff p) :
    (peek b.cpu.external p).isSome := by
  obtain ⟨d,hd,_,hm⟩ := (entry hb).memory
  have := outer hp
  rw [hm,install_keeps hb.1 e d.ram p (by unfold Kept OutPT Outside; omega),
    loaded_frame d.ram p (by unfold inText inRO inData inBSS; omega),nic_keeps hb.1 hd p hp]
  exact handoff hb.1 hp

theorem TrapBacked.boot (hb : Booted pin w e b) : TrapBacked b.cpu.external := by
  intro p hp
  rcases hp with stack | ist
  · change 0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000 at stack
    exact initial_present hb p (.inr (.inl (.inr (by omega))))
  · exact present hb (.inl ist)

theorem SlotBacked.boot (hb : Booted pin w e b) (j : Fin 16) : SlotBacked b.cpu.external j :=
  fun _ hp => present hb (.inr ⟨j,hp⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem TrapBacked.frame (h : TrapBacked m) (hf : Frame (TrapFrameBytes c6iMetalLayout) m n) :
    TrapBacked n := by
  intro p hp
  rw [hf p hp]
  exact h p hp

omit [Kernel.Proofs.NetworkConfig] in
theorem SlotBacked.frame (h : SlotBacked m i) (hf : Frame (c6iMetalLayout.slotRange i).contains m n) :
    SlotBacked n i := by
  intro p hp
  rw [hf p hp]
  exact h p hp

omit [Kernel.Proofs.NetworkConfig] in
theorem trap_off_nic (hw : valid w) (h : TrapFrameBytes c6iMetalLayout p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  intro nic
  have := RunSecurity.nic_bound hw nic
  change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem TrapBacked.store {u : Uart.Bus} (h : TrapBacked u.ram) (a : Addr)
    {k : Nat} (v : BitVec k) : TrapBacked (X86Proofs.memStore u a v).ram :=
  fun p hp => BusMemory.store_present u a v p (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem backing_after {t : BusCpu} (hw : valid w) (step : BusStep e b t)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (trap : TrapBacked b.cpu.external) (slots : ∀ j, SlotBacked b.cpu.external j)
    (store : ∀ p, (peek b.cpu.external p).isSome → (peek t.external.ram p).isSome) :
    TrapBacked (complete e b t).1.cpu.external ∧
      ∀ j, SlotBacked (complete e b t).1.cpu.external j :=
  ⟨TrapBacked.frame (m := t.external.ram) (fun p hp => store p (trap p hp))
    (device_frame_on step.retire step.ram dma bar fun _ => trap_off_nic hw),
   fun j => SlotBacked.frame (m := t.external.ram) (fun p hp => store p (slots j p hp))
    (device_frame_on step.retire step.ram dma bar fun _ hp hn =>
      RunSecurity.nic_outside_slot hw hn j hp)⟩

end Kernel.Proofs.Direct.UserRun
