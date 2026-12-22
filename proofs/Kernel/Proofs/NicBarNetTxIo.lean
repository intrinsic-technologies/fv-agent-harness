import Kernel.Proofs.NicBarNetTxTick
import Kernel.Proofs.NetRunProtection
import Kernel.Proofs.AssemblyTransport
import Kernel.Proofs.NicBarNetTxSentAt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j k : Nat}

theorem guardTxIo (ledger : NetRun.Ledger w e sig b k)
    (kernel : (traceWith e sig b k).cpu.CPL = 0)
    (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (mmio : (obsWith e sig b k).mmioWrites = [])
    (frames : Tx.txFramesCounterVal FsRun.lm (traceWith e sig b (k+1)) =
      Tx.txFramesCounterVal FsRun.lm (traceWith e sig b k))
    (bytes : Tx.txBytesCounterVal FsRun.lm (traceWith e sig b (k+1)) =
      Tx.txBytesCounterVal FsRun.lm (traceWith e sig b k))
    (online : Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)) ↔
      Tx.nicOffline FsRun.lm (traceWith e sig b k))
    (count : memLoad (traceWith e sig b (k+1)).cpu.external 0x62a9e0 16 =
      memLoad (traceWith e sig b k).cpu.external 0x62a9e0 16)
    (buffer : Tx.nicOffline FsRun.lm (traceWith e sig b k) →
      Frame (Tx.bufferRange 0).contains (traceWith e sig b k).cpu.external
        (traceWith e sig b (k+1)).cpu.external)
    (stores : Transport.ioStores FsRun.lm pin (traceWith e sig b) k
      (storesAt e (steppedWith e sig b k)))
    (sent : SentAt w e sig b k)
    (serviceAt : RunIngress.ServiceAt e (steppedWith e sig b k))
    (rows : SysTransition.RowsAt e sig b k) : NetRun.GuardStep w e sig b k := by
  have noBell : Tx.txDoorbellWrites (obsWith e sig b k) = [] := by
    unfold Tx.txDoorbellWrites
    rw [mmio]
    rfl
  have notUser : ¬ (traceWith e sig b k).cpu.CPL = 3 := by
    rw [kernel]
    decide
  refine
    { boundary := ⟨?_,fun user => (notUser user).elim,.inr (.inl ⟨j,34,req⟩)⟩
      frameCharge := Nat.le_of_eq frames.symm
      byteCharge := Nat.le_of_eq bytes.symm
      frameCap := by rw [frames]; exact ledger.frames
      byteCap := by rw [bytes]; exact ledger.bytes
      admin := fun up => by rw [count]; exact ledger.admin fun off => up (online.mpr off)
      down := fun _ off => ⟨online.mpr off,noBell,buffer off⟩
      bell := fun bell => (bell noBell).elim
      sent := sent
      denied := ?_
      quiet := fun user => (notUser user).elim
      stores := stores
      rx := ?_
      service := serviceAt
      rows := rows }
  · intro _ hit
    exact (pc hit).elim
  · intro i ent
    exact (notUser ent.1).elim
  · intro evt mem
    rw [mmio] at mem
    cases mem

theorem guardKernel (hb : Booted pin w e b) (ledger : NetRun.Ledger w e sig b k)
    (s : RunService.GuardedCpu w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (chk : SlotModel.KernelChecked w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (fr : Frame (fun p => NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external)
    (sent : SentAt w e sig b k)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k))
    (rows : SysTransition.RowsAt e sig b k) : NetRun.GuardStep w e sig b k := by
  have dma := (DmaRun.config hb sig k).1
  change (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  have budget := NetRun.budget_eq (fr.mono fun _ h => .inl h)
  have area : Inside (Window 0x62a9e0 2) 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have count := (fr.mono fun _ h => .inr h).load (a := 0x62a9e0) (n := 16) (area.sub 0 2 (by decide))
  have flag := flagSame s edge dma
  obtain ⟨u,bus,_⟩ := retired_iff.mp edge
  have input : ∀ p, (Tx.bufferRange 0).contains p → DmaRun.InputByte p :=
    fun _ h => DmaRun.buffer_input (id := 0) (by decide) h
  refine guardTxIo ledger s.priv pc req s.empty budget.1 budget.2 ?_ count ?_
    (NetRun.kernel_guard hb rfl edge chk).2 sent service rows
  · show ramReadU32 _ KernelLinkMap.pinned.nicOnlineFlag = 0 ↔
      ramReadU32 _ KernelLinkMap.pinned.nicOnlineFlag = 0
    rw [flag]
  · intro _
    exact ((s.cpu.bus bus).mono fun _ hit => DmaRun.input_dma _ (input _ hit)).trans
      ((DmaRun.inputs_after hb bus (service.targets bus)).mono input)

end Kernel.Proofs.Direct.SlotModel.NetRow
