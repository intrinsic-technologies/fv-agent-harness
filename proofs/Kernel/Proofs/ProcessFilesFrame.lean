import Kernel.Proofs.ProcessFiles

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {s : TraceStates} {j t : Nat} {i : Slot}

theorem generation_read (m : Ram) (u : Inode) : generation m u = inoId m u.val := by
  have bound := inodeAddr_bounds u.isLt
  exact (PrepMap.load64 m (a := inodeAddr u.val) (by omega)).symm

theorem poolAddress {page pos : Nat} (lim : page ≤ 64 * FsRun.poolWords) :
    c6iMetalLayout.ramfsPool.contains (c6iMetalLayout.ramfsPool.base +
      BitVec.ofNat 64 ((page-1)*4096 + pos%4096)) := by
  let pa : Addr := 0x100000000 + BitVec.ofNat 64 ((page-1)*4096 + pos%4096)
  change 0x100000000 ≤ pa.toNat ∧ pa.toNat < 47 * 2^30
  rw [FsRun.pool_size.2.1] at lim
  have addr : pa.toNat = 0x100000000 + ((page-1)*4096 + pos%4096) :=
    addr_sum _ _ (by change 0x100000000 + _ < _; omega)
  omega

theorem contents_frame (fs : RamfsInv FsRun.poolWords m) (header : MetaAgree m n)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m n) (u : Inode) :
    contents n u = contents m u := by
  apply List.ext_getElem
  · simp only [contents,List.length_ofFn,size_read,header.size u.isLt]
  intro pos _ lt
  rw [contents,List.length_ofFn,size_read] at lt
  have limit := fs.size u.val u.isLt
  have idx : pos / 4096 < 2048 := by omega
  simp only [contents,List.getElem_ofFn,byte,block_read _ u idx,← header.blk _ _ u.isLt idx]
  split
  · rfl
  ·
    unfold ramReadByte
    exact congrArg (fun v : Option UInt8 => v.getD 0)
      (pool _ (poolAddress (pos := pos) (fs.blk _ _ u.isLt idx)))

theorem delta_frame {x y : PlatformState}
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (header : MetaAgree x.cpu.external y.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) :
    Delta x y i := by
  intro u _
  have gen : generation y.cpu.external u = generation x.cpu.external u := by
    rw [generation_read,generation_read,header.id u.isLt]
  exact ⟨fun changed => (changed gen).elim,
    fun _ changed => (changed (contents_frame fs header pool u)).elim⟩

theorem refused (fs : RamfsInv FsRun.poolWords (s j).cpu.external)
    (header : MetaAgree (s j).cpu.external (s t).cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains (s j).cpu.external (s t).cpu.external)
    (result : (s t).cpu.GPR[0] = 0xfffffffffffffff3) :
    ProcessView.Files.Effect s i j t := by
  refine ⟨delta_frame fs header pool,.inl ?_,?_⟩
  · rw [result]; decide
  · intro _ existsCode
    rw [result] at existsCode
    contradiction

end Kernel.Proofs.Direct.ProcessFiles
