import Kernel.Proofs.HighCopyRanges
import Kernel.Proofs.FsRunPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.HighCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev PoolBacked (m : Ram) := GrubBoot.Backed m c6iMetalLayout.ramfsPool

namespace PoolBacked

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {m n : Ram} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
private theorem bounds (hp : c6iMetalLayout.ramfsPool.contains p) :
    0x100000000 ≤ p.toNat ∧ p.toNat < 47 * 2^30 := hp

omit [Kernel.Proofs.NetworkConfig] in
private theorem from_pool (w : InitialWorld) (m : Ram) :
    PoolBacked (backing w c6iMetalLayout.ramfsPool m) := by
  intro q hq
  have := bounds hq
  change (peek (put m 0x100000000 (43 * 2^30)
    (fun i => w.bootHandoff.byte (0x100000000 + BitVec.ofNat 64 i))) q).isSome
  rw [peek_put _ _ _ _ _ (by decide),ite_eq_left (by omega)]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem handoff (hw : valid w) : PoolBacked (handoffRam w) := by
  unfold handoffRam
  rw [hw.1.layoutIsC6iMetal]
  apply LoaderSpan.backed_frame (from_pool w _)
  apply Frame.list
  intro i _ r
  unfold backing
  apply Frame.fold
  intro j hj acc
  apply Frame.write
  intro hp
  obtain ⟨lo,hi,_⟩ := c6iMetalLayout_slotBounds i
  have bound := (bounds hp).2
  rw [addr_sum _ _ (by omega)] at bound
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem off_nic (hw : valid w) (q : Addr) (hq : c6iMetalLayout.ramfsPool.contains q) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q := by
  intro nic
  have := RunSecurity.nic_bound hw nic
  have := bounds hq
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem boot_nic (hw : valid w) {d : BootNic}
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase m = some d) :
    Frame c6iMetalLayout.ramfsPool.contains m d.ram := by
  have lo : w.layout.nicDma.base.toNat + w.layout.nicDma.size ≤ enaBarLo := by
    rw [hw.1.layoutIsC6iMetal]
    decide
  unfold bootNic enaConfigAt at hd
  rw [dite_eq_left ⟨hw.1.nicMmioBaseValid,lo⟩,Option.map_some] at hd
  have eq := Option.some.inj hd
  subst d
  have uart : Frame c6iMetalLayout.ramfsPool.contains m (zeroPhysRange Uart.page m) := by
    apply Frame.zero_range
    refine ⟨by decide,?_⟩
    intro q hq
    have := bounds hq
    right
    change 0xea601000 ≤ q.toNat
    omega
  refine uart.trans ?_
  intro q hq
  apply Ena.initializeBar0_preserves_outside
  exact fun bar => off_nic hw q hq (.inr bar)

theorem boot (hb : Booted pin w e b) : PoolBacked b.cpu.external := by
  obtain ⟨d,hd,_,hm⟩ := (entry hb).memory
  intro q hq
  have := bounds hq
  have := (key_length (w := w) hb.1).2.1
  change (peek b.cpu.external q).isSome
  rw [hm,installed,hb.1.1.layoutIsC6iMetal,payload_install hb.1,
    peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega)]
  split
  · rfl
  split
  · rfl
  rw [paging_frame _ q (by unfold OutPT Outside; omega),
    install_frame hb.1 _ _ _ q (by unfold Kept; omega),
    loaded_frame _ q (by unfold inText inRO inData inBSS; omega),boot_nic hb.1 hd q hq]
  exact handoff hb.1 q hq

omit [Kernel.Proofs.NetworkConfig] in
theorem keep (h : PoolBacked m) (f : ∀ q, (peek m q).isSome → (peek n q).isSome) :
    PoolBacked n := fun q hq => f q (h q hq)

omit [Kernel.Proofs.NetworkConfig] in
theorem store (h : PoolBacked m) (a : Addr) {k : Nat} (v : BitVec k) :
    PoolBacked (memStore m a v) := LoaderSpan.backed_store h a v

omit [Kernel.Proofs.NetworkConfig] in
theorem after (h : PoolBacked m) (hw : valid w) {o : StepObs}
    (step : Kernel.Proofs.Checked.Platform.step e b = .next c o) (ret : retiredMemory e b = some m)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    PoolBacked c.cpu.external :=
  LoaderSpan.backed_frame h (device_frame_on step ret dma bar (off_nic hw))

omit [Kernel.Proofs.NetworkConfig] in
theorem span (h : PoolBacked m) {dst d : Addr} {k : Nat} {P : Addr → Prop}
    (s : FsRun.PoolSpan w dst d k) : HighCert.Region P m dst d k := by
  have lo : c6iMetalLayout.ramfsPool.base.toNat ≤ d.toNat := by
    change 0x100000000 ≤ _
    have := s.start
    omega
  rw [← kvaddr s.high]
  exact pool_region lo s.stop h

end PoolBacked
end Kernel.Proofs.Direct.HighCopy
