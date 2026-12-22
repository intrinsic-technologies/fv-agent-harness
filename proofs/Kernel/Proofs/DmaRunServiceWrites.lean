import Kernel.Proofs.DmaRunPrepareWrites
import Kernel.Proofs.RxPost

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {i : Ena.Input}
  {f : Option ByteArray} {P : Addr → Prop}

structure ServiceTargets (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) : Prop where
  prepare : PrepareTargets cfg d m i
  tx : TxGeometry (prepareService cfg d m i (barEvents cfg m)).nic
  asyncRx : RxPost.Targets cfg (applyBar0Writes cfg d m i).nic

def ServiceStore (a : Nat) : Prop :=
  PrepareStore a ∨ (0x1603000 ≤ a ∧ a < 0x1603800) ∨ (0x1610000 ≤ a ∧ a < 0x1620000)

theorem ServiceStore.disjoint (p : Addr) (hp : ServiceStore p.toNat) : ¬ InputByte p := by
  rcases hp with front | rest
  · exact PrepareStore.disjoint p front
  unfold InputByte
  omega

theorem io_writes (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : PrepareTargets cfg d m i)
    (tx : TxGeometry (prepareService cfg d m i (barEvents cfg m)).nic) :
    WritesIn (beginStep cfg d m) (applyBar0Writes cfg d m i) ServiceStore := by
  have front : WritesIn (beginStep cfg d m) (prepareService cfg d m i (barEvents cfg m))
      ServiceStore := (prepare_writes dma targets).mono (fun _ ha => .inl ha)
  exact front.trans ((transmit_writes _ i dma tx).mono (fun _ ha => .inr (.inl ha)))

theorem async_writes (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : RxPost.Targets cfg d)
    {w : DmaWrite} (hw : w ∈ (deliverAsyncRx cfg d m f i).journal) :
    (0x1605000 ≤ w.addr.toNat ∧ w.addr.toNat < 0x1606000) ∨
      (0x1610000 ≤ w.addr.toNat ∧ w.addr.toNat < 0x1620000) := by
  have base : cfg.dmaBase = 0x1600000 := by rw [Config.dmaBase,dma]; rfl
  have src := RxPost.origin targets hw
  generalize w.cause = c, w.addr = a at src ⊢
  cases src with
  | scratch pub short | payload pub short _ =>
    have small := pub.posted.1
    rw [base,addr_nat (by omega)]
    exact .inr (by omega)
  | completion _ short _ _ =>
    rw [base,addr_nat (by omega)]
    exact .inl (by omega)

theorem service_writes (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : ServiceTargets cfg d m i) (f : Option ByteArray) :
    ∀ w ∈ deviceJournal cfg d m f i, ServiceStore w.addr.toNat := by
  intro w hw
  rcases List.mem_append.mp hw with pre | rx
  · obtain ⟨ws,eq,inside⟩ := io_writes dma targets.prepare targets.tx
    rw [eq] at pre
    exact inside w pre
  · rcases async_writes dma targets.asyncRx rx with cq | buf
    · exact .inl (.inr (.inr cq))
    · exact .inr (.inr buf)

theorem service_away (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : ServiceTargets cfg d m i) (f : Option ByteArray)
    (miss : ∀ p : Addr, ServiceStore p.toNat → ¬ P p) :
    JournalAway P (deviceJournal cfg d m f i) :=
  fun w hw => miss w.addr (service_writes dma targets f w hw)

theorem service_inputs (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : ServiceTargets cfg d m i) (f : Option ByteArray) :
    let io := applyBar0Writes cfg d m i
    JournalAway InputByte (deviceJournal cfg d m f i) ∧
    Frame InputByte m (deliverAsyncRx cfg io.nic io.ram f i).ram := by
  have clean := service_away dma targets f ServiceStore.disjoint
  exact ⟨clean,clean.service⟩

end Kernel.Proofs.Direct.DmaRun
