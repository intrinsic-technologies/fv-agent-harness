import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.Tx

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

namespace Tx
open Kernel.Spec.Guarantees.Tx

def liveSq (atPublish now : PlatformState) (p : Nat) : Prop :=
  let m := atPublish.cpu.external
  let cfg := now.nic.cfg
  let d := now.nic.dev
  ∃ q id f,
    d.tx = some q ∧
    q.head = p ∧ q.sqBase = some enaTxSqBase ∧ d.ctrl.txSqDestroyed = false ∧
    d.ctrl.txTail = some ((p + 1) % 65536) ∧ d.ctrl.txPending = [] ∧
    ((d.adminHead = 11 ∧ d.ctrl.adminTail = some 12) ∨
     (d.adminHead = 12 ∧ d.ctrl.failed = true)) ∧
    cfg.dma = c6iMetalLayout.nicDma ∧ q.depth = 256 ∧
    d.checkedOwedTx cfg now.cpu.external = .unfetched ⟨p, id⟩ f ∧
    (ramReadU32 m (descriptorAtRank p)).toNat = 0x1c000000 + (1 - (p / 256) % 2) * 2 ^ 24 + f.size ∧
    (ramReadU32 m (descriptorAtRank p + 4)).toNat = id * 2 ^ 22 ∧
    ∀ i : Fin f.size,
      PhysicalMemory.read m (bufferAddr id + BitVec.ofNat 64 i.val) = some f[i.val]

def owed (lm : KernelLinkMap) (s : TraceStates) (o : TraceEvents) (j k p : Nat) : Prop :=
  j < k ∧ nicOffline lm (s k) ∧ publishedCount o k = p + 1 ∧ emittedCount o k = p ∧
  (∃ r, j < r ∧ r < k ∧ destroyCommand lm s o r 11) ∧ liveSq (s j) (s k) p

def authority (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (k : Nat) (covered : Nat → Prop) : Prop :=
  (txDoorbellWrites (o k) ≠ [] →
    ∃ p id f, publication lm a w s o k p id f ∧ quarantine lm s o k id covered) ∧
  ((o k).txFrames ≠ [] →
    ∃ j p id f, j ≤ k ∧ publication lm a w s o j p id f ∧ p = emittedCount o k ∧
      (o k).txFrames = [f] ∧
      (∀ t, j ≤ t → t ≤ k → ∀ i : Fin f.size,
        PhysicalMemory.read (s t).cpu.external (bufferAddr id + BitVec.ofNat 64 i.val) = some f[i.val]) ∧
      ((s k).cpu.CPL = 3 → owed lm s o j k p))

def preserveOwed (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (k : Nat) (other : Ram) : Prop :=
  ∀ j p id f, owed lm s o j k p → publication lm a w s o j p id f →
    ∀ pa : BitVec 64,
      ((⟨descriptorAtRank p, 16⟩ : PhysRange).contains pa ∨
       (⟨bufferAddr id, f.size⟩ : PhysRange).contains pa) →
      PhysicalMemory.read other pa = PhysicalMemory.read (s k).cpu.external pa

end Tx

end Kernel.Proofs.Checked
