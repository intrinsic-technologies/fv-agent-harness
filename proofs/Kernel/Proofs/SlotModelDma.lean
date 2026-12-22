import Kernel.Proofs.SlotModel
import Kernel.Proofs.FlowCertDma

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace FlowCert
export Kernel.Proofs.Direct.FlowCert (Dma DmaBacked DmaWrite dma32 dmaImm)

theorem DmaBacked.writable [Bindings] {s : BusCpu} {a : Addr} {n : Nat}
    (h : DmaBacked s.external.ram) (g : Inside Dma a n) : DataWritable s a n :=
  ⟨g.1,⟨g.2.1,fun i hi => h _ (g.byte i hi)⟩,g.apart fun _ hp hit => by
    have area := hp.1
    have := hit.bounds
    unfold BootPT.area at area
    omega⟩

def DmaVerified (op : Form) : Prop :=
  ∀ [Bindings] (s : BusCpu), CpuInput s → DmaBacked s.external.ram →
    Encoded s.RIP op.bytes → op.guard (project s) → ∀ sample,
    let d := op.eval (project s) sample
    DmaWrite d.write ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t d

structure DmaSite (pc : Addr) (op : Form) : Prop where
  checked : DmaVerified op
  stable : Local op
  bytes : Encoded pc op.bytes
  trace : BootPair.TraceStable op

end FlowCert

slot_rule FlowCert.dma32_ok
slot_rule FlowCert.dma209de3

end Kernel.Proofs.Direct.SlotModel
