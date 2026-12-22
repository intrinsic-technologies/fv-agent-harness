import Kernel.Proofs.ProcessFilesWriteLeafSpliceSites
import Kernel.Proofs.ProcessFilesWriteLeafContents
import Kernel.Proofs.ProcessFilesFrame

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite
open SlotModel.DwordCompare.Write (kbuf count countBound countPos outsideOffset buffered spill
  CopyArea FileEntry Source fileIndex filePos)
open ProcessView.Files (Inode Description contents size)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {x y z : View} {m r : Ram} {i : Nat} {s ret v : Addr}
  {slot : Fin 16} {o : Description}

theorem poolOffset (o : Description) {p : Addr} (hp : c6iMetalLayout.ramfsPool.contains p) :
    outsideOffset o p := by
  have lo : 0x100000000 ≤ p.toNat := hp.1
  have := ofileAddr_bounds o.isLt
  unfold outsideOffset Window
  omega

theorem poolBuffer (area : CopyArea s) (x : View) {p : Addr}
    (hp : c6iMetalLayout.ramfsPool.contains p) : buffered x s p := by
  have lo : 0x100000000 ≤ p.toNat := hp.1
  have base : kbuf.toNat = 0x629980 := rfl
  have := area.hi
  have := area.lower
  have := countBound x.regs[1]
  unfold buffered spill Window
  omega

private theorem returnedContents (fs : RamfsInv poolWords m) (old : Blocks m)
    (md : Frame Metadata m x.ram) (pool : PoolFrame m x.ram) (transfer : Transfer w x s i m v r)
    (u : Inode) :
    contents r u =
      if u.val = i ∧ 0 < v.toInt then
        (contents m u).take x.regs[6].toNat ++
          List.replicate (x.regs[6].toNat - size m u) (0 : UInt8) ++
          payload x.ram v.toNat ++ (contents m u).drop (x.regs[6].toNat+v.toNat)
      else contents m u := by
  cases transfer with
  | skipped reason fr same =>
    have notPos : ¬ 0 < v.toInt := by
      rcases reason with ⟨rfl,_⟩ | rfl <;> decide
    rw [ite_eq_right (fun h : u.val = i ∧ 0 < v.toInt => notPos h.2)]
    exact contents_frame fs (MetaAgree.of_agreeOn (metadata_agreement fr)
      (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])) (pool.trans same) u
  | @ran a r t k n wr fit path pad seq fr =>
    have list := contentsAfter old fs wr md pool fit pad seq fr u
    dsimp only at list
    rw [list]
    by_cases empty : k = 0
    · subst k
      rw [ite_eq_right (show ¬ (u.val = i ∧ 0 < 0) from fun h => Nat.lt_irrefl _ h.2),
        ite_eq_right (show ¬ (u.val = i ∧ 0 < (endValue 0).toInt) from
          fun h => (by decide : ¬ 0 < (endValue 0).toInt) h.2)]
    have := wr.limit
    have nat : (bump k).toNat = k := addr_nat (by omega)
    have nz : bump k ≠ 0 := by
      intro zero
      rw [zero] at nat
      exact empty nat.symm
    have pos : 0 < (bump k).toInt := by
      rw [BitVec.toInt_eq_toNat_cond,nat]
      split <;> omega
    rw [endValue,ite_eq_right nz,nat]
    simp [pos,Nat.pos_of_ne_zero empty]

theorem spliceOfRecorded (src : Source w slot s ret x) (entry : FileEntry x slot s ret o y)
    (q : RecordedAt w s x o v y z) : Splice x o v y z := by
  change Transfer w y (s-64) (fileIndex x o) x.ram v z.ram at q
  refine ⟨q.change,?_,?_⟩
  · intro ok
    obtain ⟨le,empty⟩ := q.count ok
    have bound := countBound x.regs[1]
    have len : y.regs[1].toNat = count x.regs[1] := by
      rw [entry.len,SlotModel.DwordCompare.Write.size,bump,addr_nat (by omega)]
    rw [len] at le
    refine ⟨le,fun zero => ?_⟩
    apply Classical.byContradiction
    intro h
    have pos := countPos h
    rw [empty zero] at len
    exact (Nat.ne_of_gt pos) len.symm
  intro old u
  have pool : PoolFrame x.ram y.ram :=
    entry.frame.mono fun _ hp => ⟨poolBuffer src.area x hp,poolOffset o hp⟩
  have list := returnedContents src.tables.boot.fs old (entry.meta src.area) pool q u
  rw [entry.offset] at list
  exact list

theorem spliceBody : SpliceBody := by
  intro w i s ret x hw C src o reg
  obtain ⟨n,v,small,body⟩ := recordedBody hw C src o reg
  refine ⟨n,v,small,fun y entry => ?_⟩
  exact (body y entry).weaken fun z h => ⟨h.1,spliceOfRecorded src entry h.2⟩

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
