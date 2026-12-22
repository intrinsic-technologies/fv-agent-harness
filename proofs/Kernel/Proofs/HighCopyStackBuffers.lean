import Kernel.Proofs.HighCopyStackBytes
import Kernel.Proofs.UserCopyRunSuccess

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.RunService (Reading Origin Ends source Held)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {m : Ram} {i : Fin 16} {va s ret d len v : Addr}
variable {D area : Addr → Prop} {x y z : View} {c : RxCompletion}
variable {e : PlatformEnv} {sig : SignalSchedule} {b base : PlatformState}
variable {k h : Nat} {live : List RxCompletion}

theorem Buffers.receive (active : Reading e sig base h c live k b)
    (tree : UserState.Tree b.cpu.external i) (back : UserRun.SlotBacked b.cpu.external i)
    (low : 0x1220010 ≤ s.toNat) (high : s.toNat+80 ≤ 0x123fff8) (fit : len.toNat ≤ c.len) :
    Buffers SlotModel.HighCert.Writable (Held c) true i (source c) (source c) len s b.cpu.external := by
  have pkt := HighCopy.packet_at active
  have start : 0x1610000 ≤ (source c).toNat := pkt.range.1
  have stop : (source c).toNat + c.len ≤ 0x1620000 := pkt.range.2.2
  obtain ⟨spill,apart,fixed⟩ := HighCopy.dma_buffers (n := len.toNat) i low high start (by omega)
  refine ⟨tree,back,?_,pkt.stable fit,spill,apart,fun _ => fixed⟩
  have read := pkt.read.sub 0 len.toNat (by omega)
  rw [show bump 0 = 0#64 from rfl,BitVec.add_zero] at read
  exact read

theorem Buffers.transmit (dma : FlowCert.DmaBacked m)
    (tree : UserState.Tree m i) (back : UserRun.SlotBacked m i)
    (low : 0x1220010 ≤ s.toNat) (high : s.toNat+80 ≤ 0x123fff8)
    (lo : enaTxBufBase ≤ d.toNat) (hi : d.toNat+len.toNat ≤ enaTxBufBase + enaTxBufPoolSize) :
    Buffers SlotModel.HighCert.Writable (Window d.toNat len.toNat) false i d d len s m := by
  have start : 0x1620000 ≤ d.toNat := lo
  have stop : d.toNat+len.toNat ≤ 0x1630000 := hi
  obtain ⟨spill,apart,fixed⟩ := HighCopy.dma_buffers (d := d) (n := len.toNat)
    i low high (by omega) stop
  exact ⟨tree,back,SlotModel.HighCopy.tx_store dma lo hi,HighCopy.dma_stable (by omega),
    spill,apart,fun _ => fixed⟩

end Kernel.Proofs.Direct.UserCopy.Bulk
