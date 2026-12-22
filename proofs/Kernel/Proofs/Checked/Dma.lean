import Kernel.Proofs.Checked.Tx
import Kernel.Spec.Guarantees.Dma
import Kernel.Spec.PageTable

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

namespace Dma
open Kernel.Spec.Guarantees.Dma
open Kernel.Spec.Guarantees.Tx

def adminReply (lm : KernelLinkMap) (s : TraceStates) (o : TraceEvents) (k : Nat)
    (d d' : Kernel.Spec.Ena.Device) (u : Kernel.Spec.Ena.Input) (ws : List Kernel.Spec.Ena.DmaWrite) : Prop :=
  otherWrites ws = [] ∨
  ∃ r h, r < k ∧ destroyCommand lm s o r h ∧ nicOffline lm (s k) ∧
    d.adminHead = h ∧ d.ctrl.adminTail = some (h + 1) ∧ u.adminReady = true ∧
    d'.adminHead = h + 1 ∧ d'.ctrl.adminTail = none ∧
    (otherWrites ws).map (fun x => x.addr.toNat) = adminAddresses h (u.adminExtended != 0) ∧
    (∀ t, r ≤ t → t < k → ∀ x ∈ (o t).deviceJournal,
      ¬ within x (enaAcqBase + 64 * (h % 32)) 64) ∧
    (∀ t < k, (s t).cpu.CPL = 3 → otherWrites (o t).deviceJournal = []) ∧
    ∃ cmd : Kernel.Spec.Ena.DestroyCommand,
      (s k).nic.cfg.dma = c6iMetalLayout.nicDma ∧
      (s k).nic.cfg.mmioBase = BitVec.ofNat 64 enaBarLo ∧
      h = cmd.index ∧
      d.owedDestroy (s k).nic.cfg (s k).cpu.external = some cmd ∧
      otherWrites ws = d.destroyJournal (s k).nic.cfg (s k).cpu.external u

def txCompletion (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (k : Nat)
    (d d' : Kernel.Spec.Ena.Device) (ws : List Kernel.Spec.Ena.DmaWrite) : Prop :=
  txCompletionWrites ws = [] ∨
  ∃ j p id f r fenced, publication lm a w s o j p id f ∧ j < r ∧ r < k ∧
    destroyCommand lm s o r 11 ∧ nicOffline lm (s k) ∧ publishedCount o k = p + 1 ∧
    d.ctrl.txCompleted = p ∧ d'.ctrl.txCompleted = p + 1 ∧ d'.ctrl.txPending = [] ∧
    ((d.ctrl.txPending = [id] ∧ emittedCount o k = p + 1) ∨
     (Kernel.Proofs.Checked.Tx.owed lm s o j k p ∧ (o k).txFrames = [f])) ∧
    (txCompletionWrites ws).map (fun x => x.addr.toNat) = txCompletionAddresses p ∧
    (∀ x ∈ txCompletionWrites ws, x.cause = .txCq id p fenced) ∧
    (∀ t < k, ∀ x ∈ (o t).deviceJournal, ∀ i flag, x.cause ≠ .txCq i p flag) ∧
    (d.checkedOwedTx (s k).nic.cfg (s k).cpu.external = .fetched ⟨p, id⟩ ∨
     d.checkedOwedTx (s k).nic.cfg (s k).cpu.external = .unfetched ⟨p, id⟩ f)

def stepConfined (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) : Prop :=
  let s := traceWith env sig b₀
  let o := obsWith env sig b₀
  let b := steppedWith env sig b₀ k
  let after := s (k + 1)
  let ws := Kernel.Proofs.Checked.Platform.scheduledWrites env b
  let d := b.nic.dev
  let d' := after.nic.dev
  after.nic.cfg = b.nic.cfg ∧
  ∃ m,
    retiredMemory env b = some m ∧
    AgreeOn (NicMemory a w) m b.cpu.external ∧
    Kernel.Proofs.Checked.Platform.deviceJournal env b m = ws ∧ (o k).deviceJournal = ws ∧
    after.cpu.external = Kernel.Spec.Ena.replayWrites m ws ∧
    (∀ x ∈ ws,
      NicMemory a w x.addr ∧
      dmaAddressUnmapped b.cpu.external x.addr ∧
      (∀ i : Fin 16, ¬ (a.layout.slotRange i).contains x.addr) ∧
      receiveWrite d d' x) ∧
    adminReply lm s o k d d' (env.nicInput b.stepNum) ws ∧
    aenqResidual d d' (env.nicInput b.stepNum) ws ∧
    txCompletion lm a w s o k d d' ws

end Dma

end Kernel.Proofs.Checked
