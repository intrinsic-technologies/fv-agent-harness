import Kernel.Proofs.ProcessFileRegularCountDirectory
import Kernel.Proofs.ProcessFilesMkdirAccount
import Kernel.Proofs.ProcessFilesRemoveTransition

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (load_apart)
open SlotModel.FsRun.Paths.Remove (Edited)
open SlotModel.FsRun.Open.Rollback (unlinked links)
open ProcessFilePool.Accounting (Same)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem afterUnlink {m : Ram} {k : Nat} {rs : ProcessRun.Regs} {x : View}
    (lo : 4 ≤ k) (hi : k < 256) (edit : Edited rs m k x)
    (old : account m) : account x.ram := by
  have link : Same m (unlinked m k) k := by
    have := inodeAddr_bounds hi
    have offset : (inodeAddr k + 32).toNat = (inodeAddr k).toNat + 32 :=
      fieldAddr_toNat hi (c := 32) (by decide)
    have := links hi
    unfold Same inoRefs inoId unlinked
    constructor <;> exact load_apart _ (by omega) (by omega) (by omega)
  refine releaseChange (s := 0x123fef8) lo hi ⟨by decide,by decide⟩
    (removeChange edit lo hi) old ?_
  intro survive
  rcases edit.2.2 with kept | ⟨z,_,_,zero,cleared⟩
  · rw [kept]
    exact link
  rcases survive with live | counted
  · rw [cleared] at live
    exact absurd (clearGeneration hi z) live
  exact absurd (link.1.symm.trans zero) counted

theorem removeAccount [Kernel.Proofs.NetworkConfig] : AtResult account RemoveAt := by
  intro w e sig b j i n ip t c _ _ out old
  obtain ⟨_,_,_,_,h,arr,_,_,_,_,_,call,_,mt,_,post,_,y,rel,result⟩ := out
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,matchH⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd matchH)
  have first := removeResolvedFrame (h := h) call mt post
  have prior := framed (mkdirRecords first) (reply before old)
  refine framed (m := y.ram) (rel.mem.mono fun _ hp => hp.input) ?_
  rcases result with ⟨_,_,back⟩ | ⟨ok,edit⟩
  · rw [back.ram]
    exact prior
  exact afterUnlink ok.lo ok.hi edit prior

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
