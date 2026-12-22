import Kernel.Proofs.ProcessFilePoolPipeStep
import Kernel.Proofs.ProcessFilePoolIntervals

namespace Kernel.Proofs.Direct.ProcessFilePool.Pipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000

variable {s : TraceStates} {i j : Nat} {x y : PlatformState}
  {fd : Nat} {o : Description} {u : Inode}

theorem transfer (fr : Frame (Shield x.cpu.external) x.cpu.external y.cpu.external)
    (held : File x 1 fd o u) :
    File y 1 fd o u ∧ generation y.cpu.external u = generation x.cpu.external u := by
  obtain ⟨⟨f,eq,idx,busy⟩,kind,obj⟩ := held
  have filled : memLoad x.cpu.external (Transport.fdAddr link 1 f) 16 ≠ 0 := by
    rw [(FsRecovery.descriptor_reads _ _ _).1]
    intro zero
    have z : ramReadU16 x.cpu.external (Transport.fdAddr link 1 f) = 0 :=
      UInt16.toBitVec_inj.mp zero
    rw [z] at idx
    change 0 = o.val + 1 at idx
    omega
  have cell : Inside (Shield x.cpu.external) (Transport.fdAddr link 1 f) 2 := by
    unfold Inside
    rw [FsRecovery.descriptor_nat,show (1 : Fin 16).val = 1 from rfl]
    exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨f,filled,lo,hi⟩)⟩
  have same : ramReadU16 y.cpu.external (Transport.fdAddr link 1 f) =
      ramReadU16 x.cpu.external (Transport.fdAddr link 1 f) := by
    apply UInt16.toBitVec_inj.mp
    rw [← (FsRecovery.descriptor_reads _ _ _).1,← (FsRecovery.descriptor_reads _ _ _).1]
    exact fr.load cell
  have active : FsRun.Create.refs x.cpu.external o.val ≠ 0 := by
    have := FsRun.file_nat o.isLt
    unfold FsRun.Create.refs
    rw [PrepMap.load32 _ (a := Transport.openFileAddr FsRun.lm o.val) (by omega)]
    exact fun zero => busy (UInt32.toBitVec_inj.mp zero)
  have row : Inside (Shield x.cpu.external) (Transport.openFileAddr link o.val) 12 := by
    unfold Inside
    rw [FsRun.file_nat o.isLt]
    exact ⟨by omega,by omega,fun _ lo hi => .inr (.inr ⟨o,active,lo,hi⟩)⟩
  have r := LoaderSpan.word32 fr (Transport.openFileAddr link o.val) (fun j h => row.byte j (by omega))
  have k := LoaderSpan.word32 fr _ ((row.sub 4 4 (by decide)).byte)
  have p := LoaderSpan.word32 fr _ ((row.sub 8 4 (by decide)).byte)
  refine ⟨⟨⟨f,eq,(congrArg UInt16.toNat same).trans idx,fun zero => busy (r.symm.trans zero)⟩,
    k.symm ▸ kind,(congrArg UInt32.toNat p).trans obj⟩,?_⟩
  rw [ProcessFiles.generation_read,ProcessFiles.generation_read]
  have := inodeAddr_bounds u.isLt
  exact fr.load (a := inodeAddr u.val) (n := 64)
    ⟨by omega,by omega,fun _ lo hi => .inl (.inr ⟨by omega,by omega⟩)⟩

theorem keeps (frames : ∀ l, i ≤ l → l < j →
    Frame (Shield (s i).cpu.external) (s l).cpu.external (s (l+1)).cpu.external) :
    Keeps s i j := by
  intro fd o u held l lo hi
  refine transfer ?_ held
  induction lo with
  | refl => exact .refl _
  | @step k low ih => exact (ih (by omega)).trans (frames k low hi)

end Kernel.Proofs.Direct.ProcessFilePool.Pipe
