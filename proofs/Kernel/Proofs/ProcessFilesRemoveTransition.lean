import Kernel.Proofs.ProcessFilesRemoveResult
import Kernel.Proofs.ProcessFilesRemoveEvidence
import Kernel.Proofs.ProcessFilesReadValue

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte)
open SlotModel.FsRun.Paths (pathScratch)
open SlotModel.FsRun.Paths.Remove (Edited Change)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr}
  {m : Ram} {k : Nat} {rs : ProcessRun.Regs} {x : View}

theorem removeChange (edit : Edited rs m k x) (lo : 4 ≤ k) (hi : k < 256) :
    Change k 0x123fef8 m x.ram := by
  have first := Change.clearLink m lo hi (s := 0x123fef8) ⟨by decide,by decide⟩
  rcases edit.2.2 with eq | ⟨_,freed,_,_,eq⟩
  · rw [eq]
    exact first
  rw [eq]
  exact first.trans (Change.free lo hi ⟨by decide,by decide⟩ freed)

variable [Kernel.Proofs.NetworkConfig]

theorem RemoveAt.transition (out : RemoveAt w e sig b j i ip t c) :
    Frame ReadByte (traceWith e sig b j).cpu.external c.cpu.external ∨
      ∃ m x k rs, Frame ReadByte (traceWith e sig b j).cpu.external m ∧
        4 ≤ k ∧ k < 256 ∧ Edited rs m k x ∧ Frame ReadByte x.ram c.cpu.external := by
  obtain ⟨_,_,_,_,h,arr,_,_,_,_,_,call,_,mt,_,post,_,y,rel,result⟩ := out
  have first := removeResolvedFrame (h := h) call mt post
  have safe (p : Addr) (hp : ReadByte p) : Inputs p ∧ ¬ pathScratch p := by
    have area : FsRun.Records p := by
      rcases hp with tab | row
      · exact tab.records
      exact ⟨by omega,by omega⟩
    refine ⟨area.input,?_⟩
    unfold pathScratch Window
    unfold FsRun.Records at area
    omega
  have before := arr.records.trans (first.mono safe)
  have last : Frame ReadByte y.ram c.cpu.external := rel.mem.mono fun _ hp => hp.input
  rcases result with ⟨_,_,back⟩ | ⟨ok,edit⟩
  · rw [back.ram] at last
    exact .inl (before.trans last)
  exact .inr ⟨_,_,_,_,before,ok.lo,ok.hi,edit,last⟩

end Kernel.Proofs.Direct.ProcessFiles
