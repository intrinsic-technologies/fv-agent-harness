import Kernel.Proofs.ProcessFileBytesSpec
import Kernel.Proofs.ProcessFilesFrame
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.AssemblyDriverFramedPrefix

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.SysTransition (PidStep)
open ProcessView ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a b c : PlatformState} {obs : StepObs} {i j k : Nat} {s : TraceStates}
    {m n : Ram} {u : Files.Inode} {pos : Nat}

structure Kept (m n : Ram) : Prop where
  tables : Frame FsRun.TableBytes m n
  pool : Frame c6iMetalLayout.ramfsPool.contains m n

theorem Kept.headers (h : Kept m n) : MetaAgree m n :=
  MetaAgree.of_agreeOn (FsRun.metadata_agreement (h.tables.mono fun _ hp => .inl hp))
    (by simp [ramfsInvSupport])

def Throughout (s : TraceStates) (i j : Nat) : Prop :=
  ∀ l, i ≤ l → l < j → Kept (s l).cpu.external (s (l+1)).cpu.external

theorem Throughout.interval (h : Throughout s i j) (lo : i ≤ k) (hi : k ≤ j) :
    Kept (s i).cpu.external (s k).cpu.external := by
  induction lo with
  | refl => exact ⟨.refl _,.refl _⟩
  | @step t le ih =>
    have prior := ih (by omega)
    have next := h t le hi
    exact ⟨prior.tables.trans next.tables,prior.pool.trans next.pool⟩

theorem cellOfFrames (headers : MetaAgree m n)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m n)
    (fs : RamfsInv FsRun.poolWords m)
    (present : pos < Files.size n u) :
    Files.generation m u = Files.generation n u ∧ pos < Files.size m u ∧
      Files.byte m u pos = Files.byte n u pos := by
  have live : pos < Files.size m u := by
    rw [size_read,headers.size u.isLt]
    rw [size_read] at present
    exact present
  refine ⟨?_,live,?_⟩
  · rw [generation_read,generation_read,headers.id u.isLt]
  have eq := contents_frame fs headers pool u
  have index : pos < (Files.contents m u).length := by
    rw [Files.contents,List.length_ofFn]
    exact live
  have same := congrArg (fun xs : List UInt8 => xs[pos]?) eq
  change (Files.contents n u)[pos]? = (Files.contents m u)[pos]? at same
  have index' : pos < (Files.contents n u).length := by rw [eq]; exact index
  rw [List.getElem?_eq_getElem index',List.getElem?_eq_getElem index] at same
  simpa only [Files.contents,List.getElem_ofFn] using (Option.some.inj same).symm

theorem Throughout.stable (h : Throughout s i j) (fs : RamfsInv FsRun.poolWords (s i).cpu.external)
    (present : pos < Files.size (s j).cpu.external u) : Stable s i j u pos := by
  intro t lo hi
  have atT := h.interval lo hi
  have final := h.interval (Nat.le_trans lo hi) (Nat.le_refl _)
  have old := cellOfFrames final.headers final.pool fs present
  have live : pos < Files.size (s t).cpu.external u := by
    rw [size_read,← atT.headers.size u.isLt]
    have before := old.2.1
    rw [size_read] at before
    exact before
  have kept := cellOfFrames atT.headers atT.pool fs live
  exact ⟨kept.1.symm.trans old.1,live,kept.2.2.symm.trans old.2.2⟩

end Kernel.Proofs.Direct.ProcessFileBytes
