import Kernel.Proofs.AssemblyPassiveTx
import Kernel.Proofs.HighCopyIngressNetRxProtected
import Kernel.Proofs.HighCopyReceive
import Kernel.Proofs.AssemblyTransport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun (Ledger GuardStep)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k : Nat}

theorem guardRx (hb : Booted pin w e b) (ledger : Ledger w e sig b k)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35)
    (copy : Transport.receiveCopy FsRun.lm pin (traceWith e sig b) k
      (fun t => storesAt e (steppedWith e sig b t)) (CoveredPrefix e sig b))
    (log : MacLog.Replays e (steppedWith e sig b k))
    (miss : ∀ p v, (p,v) ∈ storesAt e (steppedWith e sig b k) → ¬ RxProtected p)
    (down : Tx.nicOffline FsRun.lm (traceWith e sig b k) →
      Tx.nicOffline FsRun.lm (traceWith e sig b (k+1)))
    (noTx : Tx.txDoorbellWrites (obsWith e sig b k) = [])
    (bell : ∀ evt ∈ (obsWith e sig b k).mmioWrites, evt.offset = Ena.Reg.rxSqDb →
      (traceWith e sig b k).cpu.RIP = FsRun.lm.rxDoorbellPc)
    (sent : SentAt w e sig b k) (service : RunIngress.ServiceAt e (steppedWith e sig b k))
    (old : Retained w (traceWith e sig b) (obsWith e sig b) k)
    (rows : SysTransition.RowsAt e sig b k) :
    GuardStep w e sig b k ∧ Retained w (traceWith e sig b) (obsWith e sig b) (k+1) := by
  have frame := RxProtected.after hb edge log miss service
  obtain ⟨frames,bytes⟩ := Direct.NetRun.budget_eq (c := traceWith e sig b k)
    (d := traceWith e sig b (k+1)) (frame.mono fun _ hp => .inl hp)
  have count : memLoad (traceWith e sig b (k+1)).cpu.external 0x62a9e0 16 =
      memLoad (traceWith e sig b k).cpu.external 0x62a9e0 16 :=
    frame.load ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨lo,hi⟩)⟩
  have kernel := (req.2.2.2.2 k req.1 (Nat.le_refl _)).1
  have notUser : ¬ (traceWith e sig b k).cpu.CPL = 3 := by rw [kernel]; decide
  refine ⟨?_,old.preserve noTx fun _ _ hi _ _ => frame.mono fun _ hp => RxProtected.input hi hp⟩
  exact
    { boundary := ⟨copy,fun user => (notUser user).elim,.inr (.inl ⟨j,35,req⟩)⟩
      frameCharge := Nat.le_of_eq frames.symm
      byteCharge := Nat.le_of_eq bytes.symm
      frameCap := by rw [frames]; exact ledger.frames
      byteCap := by rw [bytes]; exact ledger.bytes
      admin := fun up => by rw [count]; exact ledger.admin fun off => up (down off)
      down := fun _ off => ⟨down off,noTx,frame.mono fun _ => RxProtected.buffer⟩
      bell := fun hit => (hit noTx).elim
      sent := sent
      denied := fun _ ent => (notUser ent.1).elim
      quiet := fun user => (notUser user).elim
      stores := rxIoStores req miss
      rx := fun evt mem db => ⟨bell evt mem db,j,req⟩
      service := service
      rows := rows }

end Kernel.Proofs.Direct.SlotModel.NetRow
