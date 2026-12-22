import Kernel.Proofs.DmaRun
import Kernel.Proofs.EgressRunWire
import Kernel.Proofs.NetRunFirst
import Kernel.Proofs.RunIngressCoverage
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.SlotModelWrites

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun (BudgetBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k n : Nat} {p : Addr}

def RxProtected (p : Addr) : Prop :=
  BudgetBytes p ∨ Window 0x62a9e0 2 p ∨
    (0x1604000 ≤ p.toNat ∧ p.toNat < 0x1605000) ∨ (0x1620000 ≤ p.toNat ∧ p.toNat < 0x1630000)

theorem RxProtected.buffer (hp : (Tx.bufferRange 0).contains p) : RxProtected p := by
  change 0x1620000 ≤ p.toNat ∧ p.toNat < 0x1620000 + 2048 at hp
  exact .inr (.inr (.inr (by omega)))

theorem RxProtected.input {r : Nat} (hi : n ≤ 1514) (hp : EgressRun.Input r n p) :
    RxProtected p := by
  rcases hp with desc | buf
  · change (BitVec.ofNat 64 (0x1604000 + 16 * (r % 256))).toNat ≤ p.toNat ∧
      p.toNat < (BitVec.ofNat 64 (0x1604000 + 16 * (r % 256))).toNat + 16 at desc
    rw [addr_nat (by omega)] at desc
    exact .inr (.inr (.inl (by omega)))
  · change 0x1620000 ≤ p.toNat ∧ p.toNat < 0x1620000 + n at buf
    exact .inr (.inr (.inr (by omega)))

variable [Kernel.Proofs.NetworkConfig]

theorem RxProtected.after (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (log : MacLog.Replays e (steppedWith e sig b k))
    (miss : ∀ p v, (p,v) ∈ storesAt e (steppedWith e sig b k) → ¬ RxProtected p)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k)) :
    Frame RxProtected (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external := by
  obtain ⟨m,ret,cpu⟩ := RunService.cpu_frame (x := traceWith e sig b k)
    (sig := sig) (k := k) log miss
  obtain ⟨_,bus,ram,_⟩ := cpu_retirement edge
  have dma := (DmaRun.config hb sig k).1
  have bar := (DmaRun.config hb sig k).2
  have low : Frame Workspace m (traceWith e sig b (k+1)).cpu.external :=
    device_frame_on edge ret dma bar fun _ ws nic => Workspace.device hb.1 nic ws
  have tx := DmaRun.inputs_after (sig := sig) (k := k) hb bus (service.targets bus)
  rw [← Option.some.inj (ret.symm.trans ram)] at tx
  apply cpu.trans
  intro q hq
  rcases hq with budget | admin | desc | buf
  · unfold Direct.NetRun.BudgetBytes Window at budget
    exact low _ (.inl (by omega))
  · unfold Window at admin
    exact low _ (.inl (by omega))
  · exact tx _ (.inr (.inl desc))
  · exact tx _ (.inr (.inr (.inr buf)))

theorem rxIoStores (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 35)
    (miss : ∀ p v, (p,v) ∈ storesAt e (steppedWith e sig b k) → ¬ RxProtected p) :
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (steppedWith e sig b k)) := by
  intro q v hit
  exact ⟨fun lo hi => (miss q v hit (.inr (.inr (.inl ⟨lo,hi⟩)))).elim,
    fun lo hi => (miss q v hit (.inr (.inr (.inr ⟨lo,hi⟩)))).elim,fun _ _ => ⟨j,req⟩⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
