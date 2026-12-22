import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.DmaRunCapture
import Kernel.Proofs.DmaRunEvent
import Kernel.Proofs.RxPostParts
import Kernel.Spec.Guarantees.DeviceConfinement

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {cfg : Ena.Config} {m : Ram}
  {s t u : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {i : Ena.Input} {f : Option ByteArray} {x : DmaWrite}

def Regional (w : InitialWorld) (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  ∀ x ∈ t.journal, x ∈ s.journal ∨ Dma.region w x

theorem Regional.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Regional w s s :=
  fun _ hx => .inl hx

theorem Regional.trans (h : Regional w s t) (g : Regional w t u) : Regional w s u :=
  fun x hx => (g x hx).elim (h x) Or.inr

theorem TaggedWrites.regional {c : DmaCause} {A : Nat → Prop}
    (h : TaggedWrites s t c A)
    (check : ∀ x : DmaWrite, x.cause = c → A x.addr.toNat → Dma.region w x) :
    Regional w s t := by
  obtain ⟨log,eq,inside⟩ := h
  intro x hx
  rw [eq] at hx
  rcases List.mem_append.mp hx with old | new
  · exact .inl old
  obtain ⟨tag,range⟩ := inside x new
  exact .inr (check x tag range)

theorem TaggedWrites.bar (h : TaggedWrites s t .other BarStore)
    (bar : cfg.mmioBase = w.nicMmioBase) : Regional w s t := by
  apply h.regional
  intro x cause hp
  rw [Dma.region,cause]
  left
  rw [← bar]
  have lo : 0xa8000000 ≤ cfg.mmioBase.toNat := cfg.inPciHole.1
  have hi : cfg.mmioBase.toNat + 8192 ≤ 0xa8002000 := cfg.inPciHole.2
  change cfg.mmioBase.toNat ≤ x.addr.toNat ∧ x.addr.toNat < cfg.mmioBase.toNat + 8192
  unfold BarStore at hp
  omega

theorem EventPhase.regional (h : EventPhase s t i) : Regional w s t := by
  rcases h with rfl | ⟨_,_,_,_,_,_,_,_,burst⟩
  · exact .refl _
  apply (burst.tagged (A := fun a => a ∈ Dma.aenqAddresses s.nic.ctrl.produced)
    (fun _ ha => ha)).regional
  intro x cause ha
  rw [Dma.region,cause]
  unfold Dma.aenqAddresses at ha
  obtain ⟨off,mem,addr⟩ := List.mem_map.mp ha
  have bound : ∀ j ∈ ([0,1,2,3] ++ (List.range 59).map (· + 5) ++ [4] : List Nat),
      j < 64 := by decide
  have := bound off mem
  change enaAenqBase + 64 * (s.nic.ctrl.produced % 16) + off = x.addr.toNat at addr
  change Dma.within x (enaAenqBase + 64 * (s.nic.ctrl.produced % 16)) 64
  rw [Dma.within,← addr]
  omega

theorem event_region (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (regs : NicBar.AenqRegs cfg s.ram) :
    Regional w s (NicBar.eventSuffix s i) := by
  have offer : Regional w s (NicBar.offerEvent s i) := by
    dsimp only [NicBar.offerEvent]
    split
    · split
      · split <;> exact Regional.refl s
      · exact .refl _
    · exact .refl _
  exact offer.trans (send_event _ i dma (by rw [NicBar.offerEvent_ram]; exact regs)).regional

theorem deferred_region (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (layout : RxCqTarget s.nic) : Regional w s (finishRx s i) := by
  simp only [finishRx]
  split
  · rename_i c q hc hq
    split
    · obtain ⟨base,depth⟩ := layout c q hc hq
      let r := withCtrl s {s.nic.ctrl with
        pendingRx := s.nic.ctrl.rxBacklog.head?, rxBacklog := s.nic.ctrl.rxBacklog.drop 1}
      refine (rx_cq_tagged r q c base depth).regional ?_
      intro x cause addr
      rw [Dma.region,cause]
      exact addr
    · exact .refl _
  · exact .refl _

theorem Completion.regional (h : Completion s t) : Regional w s t := by
  rcases h with rfl | ⟨_,_,_,_,_,burst⟩
  · exact .refl _
  apply (burst.tagged (A := fun p => p ∈ Dma.txCompletionAddresses s.nic.ctrl.txCompleted)
    (fun _ hp => hp)).regional
  intro x cause ha
  rw [Dma.region,cause]
  obtain ⟨j,hj,addr⟩ := List.mem_map.mp ha
  have small : j < 8 := by simp at hj; omega
  change enaTxCqBase + 8 * (s.nic.ctrl.txCompleted % 256) + j = x.addr.toNat at addr
  change Dma.within x (enaTxCqBase + 8 * (s.nic.ctrl.txCompleted % 256)) 8
  rw [Dma.within,← addr]
  omega

theorem transmit_region (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (layout : TxGeometry s.nic) :
    Regional w s (serviceTx s i) := by
  have done (a : Kernel.Proofs.Checked.Ena.Step cfg m) (h : TxGeometry a.nic)
      (same : a.journal = s.journal) : Regional w s (completeTx a i.txReady) := by
    refine Regional.trans ?_ (completion a _ dma h.target).regional
    intro x hx
    exact .inl (same ▸ hx)
  dsimp only [serviceTx]
  split
  · exact done _ layout rfl
  split
  · rename_i tail _ _
    let r := withCtrl s {s.nic.ctrl with txTail := none}
    have ok : TxGeometry r.nic := ⟨layout.queue,layout.saved⟩
    exact done _ (fetch_tx ok tail).1 (fetch_tx ok tail).2
  · exact done _ layout rfl

theorem async_region (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : RxPost.Targets cfg d)
    (hx : x ∈ (deliverAsyncRx cfg d m f i).journal) : Dma.region w x := by
  have base : cfg.dmaBase = 0x1600000 := by rw [Config.dmaBase,dma]; rfl
  have src := ((RxPost.async_seen cfg d m f i).log x (List.mem_reverse.mp hx)).origin targets
  rcases x with ⟨c,a,v⟩
  change RxPost.Origin _ _ _ _ c a at src
  cases src with
  | scratch pub short | payload pub short _ =>
    have small := pub.posted.1
    refine ⟨small,?_⟩
    dsimp only [Dma.within]
    rw [base,addr_nat (by omega),show enaRxBufBase = 0x1610000 from rfl]
    omega
  | completion _ short _ _ =>
    dsimp only [Dma.region,Dma.within]
    rw [base,addr_nat (by omega),show enaRxCqBase = 0x1605000 from rfl]
    omega

theorem region_nic (h : Dma.region w x) : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w x.addr := by
  have dma : (0x1600000 ≤ x.addr.toNat ∧ x.addr.toNat < 0x1a00000) → NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w x.addr :=
    fun inside => .inl inside
  cases hc : x.cause with
  | other =>
    rw [Dma.region,hc] at h
    rcases h with bar | rest
    · exact .inr bar
    apply dma
    change (0x1600000 ≤ x.addr.toNat ∧ x.addr.toNat < 0x1600008) ∨
      (0x1602000 ≤ x.addr.toNat ∧ x.addr.toNat < 0x1602800) at rest
    omega
  | aenq p =>
    apply dma
    rw [Dma.region,hc] at h
    change 0x1607000 + 64 * (p % 16) ≤ x.addr.toNat ∧
      x.addr.toNat < 0x1607000 + 64 * (p % 16) + 64 at h
    omega
  | rxCq _ _ p =>
    apply dma
    rw [Dma.region,hc] at h
    change 0x1605000 + 16 * (p % 256) ≤ x.addr.toNat ∧
      x.addr.toNat < 0x1605000 + 16 * (p % 256) + 16 at h
    omega
  | txCq _ p _ =>
    apply dma
    rw [Dma.region,hc] at h
    change 0x1603000 + 8 * (p % 256) ≤ x.addr.toNat ∧
      x.addr.toNat < 0x1603000 + 8 * (p % 256) + 8 at h
    omega
  | bufferOnly _ id | payload _ id =>
    apply dma
    rw [Dma.region,hc] at h
    change id < 32 ∧ 0x1610000 + 2048 * id ≤ x.addr.toNat ∧
      x.addr.toNat < 0x1610000 + 2048 * id + 2048 at h
    omega

end Kernel.Proofs.Direct.DmaRun
