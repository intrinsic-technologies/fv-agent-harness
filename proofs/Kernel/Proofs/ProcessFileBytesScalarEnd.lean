import Kernel.Proofs.ProcessFileBytesExtent
import Kernel.Proofs.ProcessFileBytesPublication
import Kernel.Proofs.ProcessFileBytesSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView (Call nr Slot)
open ProcessView.Files (Inode Description Applied File)
open SlotModel.DwordCompare.Write (Source)
open ProcessFiles.WriteLeaf (Blocks Result Splice)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {C : Prop} {b : PlatformState} {k j t : Nat} {v : Addr} {o : Description}
    {z x : View} {i : Slot} {u : Inode}

theorem Unwritten.stable (r : Unwritten x o v)
    (cover : CoveredPrefix e sig b k)
    (span : Span e sig (Marked w C x o v e sig)
      k (traceWith e sig b k) t (traceWith e sig b t))
    (last : r.holds (traceWith e sig b t).cpu.external) :
    Stable (traceWith e sig b) k t r.u r.pos := by
  have atEnd := Point.sampleEq last
  have steps := (span.traced rfl cover).2.2
  intro l lo hi
  have atL : r.holds (traceWith e sig b l).cpu.external := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact (steps l lo lt).2 r
    exact last
  obtain ⟨tag,live,value⟩ := Point.sampleEq atL
  exact ⟨tag.trans atEnd.1.symm,live,value.trans atEnd.2.2.symm⟩

theorem scalarPublished
    (issue : Call pin (traceWith e sig b) i j) (num : nr (traceWith e sig b) j = 1)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (app : Applied (traceWith e sig b) j t)
    (before : Backward (traceWith e sig b) j k) (le : k ≤ t)
    (records : Frame ReadByte (traceWith e sig b j).cpu.external (traceWith e sig b k).cpu.external)
    (src : Source w i 0x123feb0 0x200cae (view (traceWith e sig b k)))
    (blocks : Blocks (traceWith e sig b k).cpu.external)
    (cover : CoveredPrefix e sig b k)
    (span : Span e sig (Marked w C (view (traceWith e sig b k)) o v e sig)
      k (traceWith e sig b k) t (traceWith e sig b t))
    (result : Result w (view (traceWith e sig b k)) i 0x123feb0 0x200cae o Splice z)
    (ax : z.regs[0] = v)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view (traceWith e sig b t)))
    (last : ∀ r : Unwritten (view (traceWith e sig b k)) o v,
      r.holds (traceWith e sig b t).cpu.external) :
    Published (traceWith e sig b) j t := by
  have reg : (traceWith e sig b t).cpu.GPR[0] = v := (congrArg (·[0]) mt.regs).trans ax
  refine publication issue (by rw [num]; decide) held app before le records ?_ ?_
  · intro inode
    rw [reg]
    exact scalarExtent src blocks result ax mt inode
  intro a p old miss
  rw [reg] at miss
  let r : Unwritten (view (traceWith e sig b k)) o v := ⟨a,p,old,miss⟩
  exact r.stable cover span (last r)

end Kernel.Proofs.Direct.ProcessFileBytes
