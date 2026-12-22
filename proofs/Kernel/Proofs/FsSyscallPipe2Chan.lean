import Kernel.Proofs.FsSyscallPipe2Head
import Kernel.Proofs.FsSyscallPipe2Rights

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe (openFile pipeHeader)
open Kernel.Proofs.Direct.FsRun (TableBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

variable {i : Fin 16} {s h r : Ram}

theorem Made.back (f : Frame TableBytes s h) (m : Made i h r) : Made i s r := by
  obtain ⟨q,f0,f1,j1,j2,inst,ends,word,ne,fne,free,z1,z2,c0,c1⟩ := m.out
  refine ⟨q,f0,f1,j1,j2,⟨inst.cell0,inst.cell1,fun k d out => ?_,inst.refs1,inst.refs2,
      fun idx n1 n2 => ?_⟩,⟨ends.row1,ends.row2,fun k n1 n2 => ?_,ends.hdr,fun p np => ?_⟩,
    fun k d out => ?_,ne,fne,?_,?_,?_,?_,?_⟩
  · exact (inst.cells k d out).trans (f.load (n := 16) (table_fd k d))
  · exact (inst.refs idx n1 n2).trans (f.load (n := 32) (table_file idx))
  · exact (ends.rows k n1 n2).trans (TableBytes.ofile f k)
  · exact (ends.hdrs p np).trans (TableBytes.header f p)
  · exact (word k d out).trans (f.load (n := 32) (TableBytes.fd k d))
  · exact (f.load (n := 32) (table_pipe q)).symm.trans free
  · rw [← TableBytes.ofile f j1]; exact z1
  · rw [← TableBytes.ofile f j2]; exact z2
  · exact (f.load (n := 16) (table_fd i f0)).symm.trans c0
  · exact (f.load (n := 16) (table_fd i f1)).symm.trans c1

theorem word_read {m n : Ram} {A : Addr} (lo : A.toNat + 4 ≤ 2^30) (h : memLoad m A 32 = memLoad n A 32) :
    ramReadU32 m A = ramReadU32 n A := by
  rw [PrepMap.load32 m lo,PrepMap.load32 n lo] at h
  exact UInt32.toBitVec_inj.mp h

theorem madeChannels {w : InitialWorld} {t : TraceStates} {k l : Nat} {owner : Direct.FsRun.Owners}
    (m : Made i (t k).cpu.external (t l).cpu.external)
    (rt : Direct.FsRun.RuntimeTables w (t l).cpu.external) (rtk : Direct.FsRun.RuntimeTables w (t k).cpu.external)
    (ch : Direct.FsRun.Channels t k owner) (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (prior : ∀ q, live lm (t l) q → live lm (t k) q) (roles : Direct.ProcessRun.Roles t l)
    (skip : ∀ q, Direct.FsRun.SkipsExec t k l q)
    (keep : ∀ p, bootPipe lm t k p → Direct.FsRun.KeepsPipe t k l p) :
    ∃ owner', Direct.FsRun.Channels t l owner' := by
  obtain ⟨q,f0,f1,j1,j2,inst,ends,word,ne,fne,free,z1,z2,_,_⟩ := m.out
  have bound (k : Fin 16) (d : Fin 32) : (fdAddr lm k d).toNat + 4 ≤ 2^30 := by
    have := fd_nat' k d
    have := k.isLt
    have := d.isLt
    omega
  refine ⟨_,pipe2Rights (i := i) (qp := q) (f0 := f0) (f1 := f1) (j1 := j1) (j2 := j2)
    (fun k d out _ => ?_) (fun j n1 n2 nz => ?_) (cell_nat _ i f0 (by have := j1.isLt; omega) inst.cell0)
    (cell_nat _ i f1 (by have := j2.isLt; omega) inst.cell1) ends.row1.2.2 ends.row2.2.2 rt rtk ch seen le
    ?_ z1 z2 prior roles (fun q _ _ _ => skip q) keep⟩
  · have w32 := word_read (bound k d) (word k d out)
    exact ⟨by rw [Direct.FsRun.fd_low,Direct.FsRun.fd_low,w32],w32⟩
  · have e := ends.rows j n1 n2
    exact ⟨fun z => nz (by rw [e]; exact z),by rw [e],by rw [e]⟩
  · have := Direct.FsRun.pipe_nat q.isLt
    have r := PrepMap.load32 (t k).cpu.external (a := pipeAddr lm q.val) (by omega)
    rw [free] at r
    exact (UInt32.toBitVec_inj (b := 0)).mp r.symm

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
