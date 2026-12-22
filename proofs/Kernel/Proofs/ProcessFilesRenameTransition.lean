import Kernel.Proofs.ProcessFilesRenameBody
import Kernel.Proofs.ProcessFilesReadValue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.Paths (pathScratch)
open SlotModel.FsRun.Rename.Trace (Accepted Unchanged Second)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr} {m n : Ram}

def RenameMutation (i : Fin 16) (m n : Ram) : Prop :=
  ∃ (a : PlatformState) (z : View) (r : Ram), Frame ReadByte m z.ram ∧
    Second a i z ∧ z.regs[0] = 0 ∧
    (view a).regs[1] = 0x123fee8 ∧ (view a).regs[8] = 0x123feec ∧
    (view a).regs[9] = 0x629540 ∧ (view a).regs[2] = 0x629440 ∧ Accepted i z.ram r ∧ Frame ReadByte r n

omit [Kernel.Proofs.NetworkConfig] in
private theorem scratchReads (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m n) :
    Frame ReadByte m n := by
  refine fr.mono fun p hp => ⟨ReadByte.input hp,?_⟩
  have low : FsRun.Records p := by
    rcases hp with table | offsets
    · exact table.records
    exact ⟨by omega,by omega⟩
  unfold FsRun.Records at low
  unfold pathScratch Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
private theorem sameReads (h : Unchanged m n) : Frame ReadByte m n := by
  rcases h with rfl | rfl
  · exact .refl _
  refine scratchReads ((SlotModel.FsRun.Rename.callFrame _).mono ?_)
  intro p hp hit
  apply hp.2
  left
  unfold Window at hit ⊢
  omega

theorem RenameAt.transition (out : RenameAt w e sig b j i ip t c) :
    Frame ReadByte (traceWith e sig b j).cpu.external c.cpu.external ∨
    RenameMutation i (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,arr,_,_,_,_,_,_,_,_,q,_,old,rel,result⟩ := out
  have after : Frame ReadByte q.ram c.cpu.external := rel.mem.mono fun _ hp => ReadByte.input hp
  rcases result with failed | ⟨_,_,_,_,a,_,z,_,_,_,new,mt,post,both,ret⟩
  · rcases failed.2 with err | ok
    · exact .inl (arr.records.trans ((scratchReads old.frame).trans ((sameReads err.2).trans after)))
    exact ok.2.elim
  have before := arr.records.trans (scratchReads both.frame)
  rcases ret.2 with err | ⟨_,ok,accepted⟩
  · exact .inl (before.trans ((sameReads err.2).trans after))
  exact .inr ⟨a,z,q.ram,before,post,ok,by rw [mt.regs,new.dir],by rw [mt.regs,new.ino],
    by rw [mt.regs,new.name],by rw [mt.regs,new.path],accepted,after⟩

end Kernel.Proofs.Direct.ProcessFiles
