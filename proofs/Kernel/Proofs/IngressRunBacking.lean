import Kernel.Proofs.BootPairReset
import Kernel.Proofs.InterruptFrameBacking
import Kernel.Proofs.RunIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {t : BusCpu} {J : Strengthening}
  {m n : Ram} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
private theorem later (w : InitialWorld) (m : Ram) (r : PhysRange)
    (lo : 0x1a00000 ≤ r.base.toNat) (hi : r.base.toNat + r.size ≤ 2^64) :
    Frame c6iMetalLayout.nicDma.contains m (backing w r m) := by
  unfold backing
  apply Frame.fold
  intro i hi' acc
  apply Frame.write
  intro hp
  change 0x1600000 ≤ _ ∧ (r.base + BitVec.ofNat 64 i).toNat < 0x1a00000 at hp
  rw [addr_sum _ _ (by omega)] at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem afterDma (w : InitialWorld) (m : Ram) :
    Frame c6iMetalLayout.nicDma.contains m
      ((List.finRange 16).foldl (fun acc i => backing w (c6iMetalLayout.slotRange i) acc)
        (backing w c6iMetalLayout.ramfsPool (backing w c6iMetalLayout.pageTables m))) := by
  apply Frame.addList
  · intro i _ r
    obtain ⟨lo,hi,_⟩ := c6iMetalLayout_slotBounds i
    exact later _ _ _ (by omega) (by omega)
  exact (later w m c6iMetalLayout.pageTables (by decide) (by decide)).trans
    (later w _ c6iMetalLayout.ramfsPool (by decide) (by decide))

omit [Kernel.Proofs.NetworkConfig] in
private theorem dmaHandoff (hw : valid w) (hp : c6iMetalLayout.nicDma.contains p) :
    (peek (handoffRam w) p).isSome := by
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
  unfold handoffRam
  rw [hw.1.layoutIsC6iMetal,afterDma w _ p hp]
  change (peek (put _ 0x1600000 0x400000
    (fun i => w.bootHandoff.byte (0x1600000 + BitVec.ofNat 64 i))) p).isSome
  rw [peek_put _ _ _ _ _ (by decide),ite_eq_left (by omega)]
  rfl

theorem dma_present (hb : Booted pin w e b) {p : Addr} (hp : c6iMetalLayout.nicDma.contains p) :
    (peek b.cpu.external p).isSome := by
  obtain ⟨d,hd,_,hm⟩ := (entry hb).memory
  have range : 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 := hp
  have noMmio : ¬ MmioMemory w p := by
    unfold MmioMemory
    rw [nic_addr hb.1]
    change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
      (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
    omega
  rw [hm,install_keeps hb.1 e d.ram p (by unfold Kept OutPT Outside; omega),
    loaded_frame d.ram p (by unfold inText inRO inData inBSS; omega),
    BootPair.reset_frame hb.1 hd p noMmio]
  exact dmaHandoff hb.1 hp

def PrivateBacked (m : Ram) : Prop :=
  ∀ p, Excluded p → (peek m p).isSome

theorem PrivateBacked.boot (hb : Booted pin w e b) : PrivateBacked b.cpu.external := by
  intro a ha
  rcases ha with ⟨dma,_⟩ | ⟨stack,lo⟩ | ⟨lo,hi,_⟩
  · exact dma_present hb dma
  · exact InterruptFrame.boot hb a ⟨lo,stack.2⟩
  · apply dma_present hb
    change 0x1605000 ≤ a.toNat at lo
    change a.toNat < 0x1606000 at hi
    change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivateBacked.frame (h : PrivateBacked m) (keep : Frame Excluded m n) :
    PrivateBacked n := by
  intro a ha
  rw [keep a ha]
  exact h a ha

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivateBacked.store {u : Uart.Bus} (h : PrivateBacked u.ram) (a : Addr)
    {len : Nat} (v : BitVec len) : PrivateBacked (memStore u a v).ram :=
  fun p hp => BusMemory.store_present u a v p (h p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivateBacked.pushed (h : PrivateBacked m) (s : X86.State Ram) (status : UInt8) :
    PrivateBacked (InterruptFrame.pushed s ⟨m,status,[],[]⟩).ram := by
  unfold InterruptFrame.pushed
  iterate 5 apply PrivateBacked.store
  exact h

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivateBacked.replay (h : PrivateBacked m) (ws : List Ena.DmaWrite) :
    PrivateBacked (Ena.replayWrites m ws) := by
  induction ws generalizing m with
  | nil => exact h
  | cons d ws ih =>
    apply ih
    intro a ha
    change (peek (PhysicalMemory.write m d.addr d.value) a).isSome
    rw [peek_write]
    split
    · rfl
    · exact h a ha

omit [Kernel.Proofs.NetworkConfig] in
theorem PrivateBacked.complete (h : PrivateBacked t.external.ram) (step : BusStep e x t) :
    PrivateBacked (Direct.complete e x t).1.cpu.external := by
  rw [← replay_complete step]
  exact h.replay _

end Kernel.Proofs.Direct.RunIngress
