import Kernel.Proofs.ServiceOpen
import Kernel.Spec.Guarantees.Tx

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false

openEnaInternals

structure PostedTx (d : Ena.Device) (m : Ram) (p id : Nat) : Prop where
  queue : ∃ q, d.tx = some q ∧ q.head = p ∧ q.sqBase = some enaTxSqBase ∧ q.depth = 256
  descriptor : ∃ desc, readBytes m (enaTxSqBase + 16 * (p % 256)) 16 = some desc ∧
    field desc 8 6 = (Tx.bufferAddr id).toNat

def TxSources (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop :=
  ∀ p id f, d.checkedOwedTx cfg m = .unfetched ⟨p,id⟩ f →
    PostedTx d m p id ∧ id < 32 ∧ f.size ≤ 2048

structure ReadsTx (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  valid : d.checkedOwedTx cfg m ≠ .invalid
  sources : TxSources cfg d m

variable {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {id : Nat}

theorem ReadsTx.idle (tail : d.ctrl.txTail = none) (empty : d.ctrl.txPending = []) :
    ReadsTx cfg d m := by
  have debt : d.checkedOwedTx cfg m = .idle := by simp [Device.checkedOwedTx,tail,empty]
  constructor <;> simp [TxSources,debt]

theorem ReadsTx.pending (tail : d.ctrl.txTail = none) (pending : d.ctrl.txPending = [id])
    (small : id < 32) : ReadsTx cfg d m := by
  have debt : d.checkedOwedTx cfg m = .fetched ⟨d.ctrl.txCompleted,id⟩ := by
    simp [Device.checkedOwedTx,tail,pending,small]
  constructor <;> simp [TxSources,debt]

end Kernel.Proofs.Direct.EgressRun
