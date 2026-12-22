import Kernel.Proofs.DmaRunControl
import Kernel.Proofs.EgressRunDebt

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open EgressRun (ReadsTx)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Ena.Config} {m n : Ram} {d z : Ena.Device}

private theorem fetched_small {id : Nat}
    (pending : d.ctrl.txPending = [id])
    (owed : d.checkedOwedTx cfg m = .fetched ⟨d.ctrl.txCompleted,id⟩) : id < 32 := by
  by_cases small : id < 32
  · exact small
  simp only [Device.checkedOwedTx,Id.run,pure,pending,ite_eq_right small] at owed
  repeat' first | contradiction | split at owed

theorem TxHeld.readsTx (h : TxHeld d z)
    (stop : (d.ctrl.txSqDestroyed = true → d.ctrl.txTail = none) →
      z.ctrl.txSqDestroyed = true → z.ctrl.txTail = none)
    (reads : ReadsTx cfg d m) (fr : Frame InputByte m n) : ReadsTx cfg z n := by
  cases live : z.ctrl.txTail with
  | none =>
    rcases pending_or_fetched reads.valid with nil | ⟨id,pending,owed⟩
    · exact .idle live (h.pending.trans nil)
    · exact .pending live (h.pending.trans pending) (fetched_small pending owed)
  | some tail =>
    obtain ⟨old,queue⟩ := h.tail tail live
    have eq : z.checkedOwedTx cfg n = d.checkedOwedTx cfg m := by
      rcases debt_at_tail reads.valid old with ⟨_,q,hq,zero⟩ | ⟨q,id,f,u⟩
      · simp [Device.checkedOwedTx,live,old,queue,hq,zero,h.pending,h.count]
      have active : d.ctrl.txSqDestroyed = false := by
        have owed := u.owed
        cases enabled : d.ctrl.txSqDestroyed
        · rfl
        · simp [Device.checkedOwedTx,old,u.queue,u.count,enabled] at owed
      have active' : z.ctrl.txSqDestroyed = false := by
        cases enabled : z.ctrl.txSqDestroyed
        · rfl
        · have dead := stop (by simp [active]) enabled
          rw [live] at dead
          contradiction
      obtain ⟨wire,hi,sz⟩ := reads.sources _ _ _ u.owed
      have hit : readTx cfg z n q = some (id,f) := by
        apply read_tx u.read u.queue wire hi sz
        apply fr.mono
        rintro _ (desc | buf)
        · exact descriptor_input desc
        · exact buffer_input hi ⟨buf.1,Nat.lt_of_lt_of_le buf.2 (Nat.add_le_add_left sz _)⟩
      simp [Device.checkedOwedTx,live,old,queue,u.queue,u.count,h.pending,h.count,active,active',
        hit,u.read]
    refine ⟨by rw [eq]; exact reads.valid,?_⟩
    intro p id f owed
    rw [eq] at owed
    obtain ⟨wire,hi,sz⟩ := reads.sources _ _ _ owed
    exact ⟨wire.frame queue (fr.mono fun _ hp => descriptor_input hp),hi,sz⟩

theorem Waiting.frame (h : Waiting cfg d m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (fr : Frame InputByte m n) : Waiting cfg d n := by
  intro tail live
  obtain ⟨cmd,head,door,owed⟩ := h tail live
  refine ⟨cmd,head,door,?_⟩
  have base : cfg.dmaBase = 0x1600000 := by rw [Config.dmaBase,dma]; rfl
  have rd (c : DestroyCommand) :
      readBytes n (cfg.dmaBase + 0x1000 + c.index * 64) 64 =
      readBytes m (cfg.dmaBase + 0x1000 + c.index * 64) 64 := by
    apply Service.read_agree
    intro j hj
    apply fr
    left
    have idx : c.index ≤ 12 := by cases c <;> decide
    rw [base,addr_nat (by omega)]
    omega
  simpa only [Device.owedDestroy,rd] using owed

end Kernel.Proofs.Direct.DmaRun
