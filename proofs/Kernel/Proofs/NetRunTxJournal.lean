import Kernel.Proofs.NetRunTxDma
import Kernel.Proofs.LoaderBoundaryAvoid

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Send.Checked
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions

open Direct.LoaderBoundary (Avoids AvoidCert)
variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {op : Form} {pc : Addr} {x : View} {Q R : View → Prop} {n k : Nat}

def Exact (J : Addr → UInt8 → Prop) (d : Write) : Prop :=
  ∀ q v, (q,v) ∈ d.journal → J q v ∧ ¬ Untouched q

theorem logged {p : Nat} {a : Addr} (g : Inside (DescriptorByte p) a 4) (v : BitVec 32) :
    Exact (Log p) (.store a v) := by
  intro q byte hit
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a q v byte).mp hit
  have desc := g.byte j hj
  refine ⟨desc,fun h => ?_⟩
  have dma := (inputDma desc.input).bounds
  rcases Direct.HighCert.Support.inputs (fun _ => False) h.1 with low | high
  · exact low.2 dma
  · omega

end Kernel.Proofs.Direct.SlotModel.NetRun.Send.Checked
