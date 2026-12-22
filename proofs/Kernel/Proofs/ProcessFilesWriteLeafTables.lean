import Kernel.Proofs.ProcessFilesWriteLeafDispatch
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.NicAdminMacWritePost

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.DwordCompare.Write (Source LowReturn RawPost Written position sizeNow
  filePos finalPos noAdvance outsideOffset fileIndex)
open SlotModel.SysSeek (ReadByte)
open ProcessView.Files (Description Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x z : View} {i : Fin 16} {s ret v : Addr} {w : InitialWorld}
  {o : Description} {m r : Ram}

theorem Limit.position (h : Limit (filePos x.ram o) v)
    (prev : (position x.ram o).toNat < 2^63) (fs : RamfsInv FsRun.poolWords x.ram)
    (bound : (ofObj x.ram o.val).toNat < 256) : (finalPos x o v).toNat < 2^63 := by
  have short : (filePos x.ram o).toNat < 2^63 := by
    unfold filePos
    split
    · exact prev
    unfold sizeNow
    have := fs.size _ bound
    omega
  unfold finalPos
  split
  · exact short
  rename_i advance
  rcases h with rfl | rfl | fit
  · exact absurd (by decide : noAdvance SlotModel.ColdGuardWrite.noSpace = true) advance
  · exact absurd (by decide : noAdvance 0 = true) advance
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

theorem rowTransport (same : FsRun.SameChannels m r) (k : Description) :
    (openFile m k).refs = (openFile r k).refs ∧
    ofKind m k.val = ofKind r k.val ∧ ofObj m k.val = ofObj r k.val := by
  have bound := ofileAddr_bounds k.isLt
  have tag : (ofileAddr k.val + 4).toNat = (ofileAddr k.val).toNat + 4 :=
    addr_sum _ 4 (by omega)
  have obj : (ofileAddr k.val + 8).toNat = (ofileAddr k.val).toNat + 8 :=
    addr_sum _ 8 (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [FsRecovery.file_refs,FsRecovery.file_refs,same.refs]
  · unfold ofKind
    rw [PrepMap.load32 m (by omega),PrepMap.load32 r (by omega)]
    exact congrArg UInt32.toBitVec (same.kind k)
  · unfold ofObj
    rw [PrepMap.load32 m (by omega),PrepMap.load32 r (by omega)]
    exact congrArg UInt32.toBitVec (same.obj k)

private theorem rowsOf (old : Regular.Tables m) (same : FsRun.SameChannels m r)
    (mode : ∀ u : Inode, inoMode r u.val = inoMode m u.val)
    (nodes : ∀ u : Inode, u = 0 ∨ inoId r u.val ≠ 0 → Regular.Node r u)
    (pos : ∀ k, (position m k).toNat < 2^63 → (position r k).toNat < 2^63) :
    Regular.Tables r := by
  refine ⟨nodes,?_⟩
  intro k busy u key
  obtain ⟨refs,tag,obj⟩ := rowTransport same k
  have row := old.rows k (fun zero => busy (refs.symm.trans zero)) u
    ((congrArg BitVec.toNat obj).trans key)
  unfold Regular.Row
  rw [mode u,← tag]
  exact ⟨fun file => ⟨(row.1 file).1,pos k (row.1 file).2⟩,row.2⟩

theorem lowBound (src : Source w i s ret x) (low : LowReturn x i s ret z)
    (k : Description) (bound : (position x.ram k).toNat < 2^63) :
    (position z.ram k).toNat < 2^63 := by
  have off := ofileAddr_bounds k.isLt
  have pos : position z.ram k = position x.ram k := by
    apply ((low.toOutcome (w := w)).frame src.area).load
    refine Inside.plus (k := 16) (by omega) (by omega) ?_
    intro p lo hi
    exact ⟨SlotModel.DwordCompare.Write.recorded w ⟨by omega,by omega⟩,
      src.area.meta x (by unfold SlotModel.DwordCompare.Write.belowBuffer; omega),
      by unfold Window; omega⟩
  rw [pos]
  exact bound

private theorem lowTables (src : Source w i s ret x) (old : Regular.Tables x.ram)
    (low : LowReturn x i s ret z) : Regular.Tables z.ram := by
  have eq := MetaAgree.of_agreeOn (FsRun.metadata_agreement (lowMetadata src.area low))
    (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])
  have same := (RawPost.tables src (.inl low)).2
  refine rowsOf old same (fun u => (eq.mode u.isLt).symm) ?_ ?_
  · intro u h
    rw [← eq.id u.isLt] at h
    unfold Regular.Node
    rw [← eq.mode u.isLt,← eq.size u.isLt]
    exact old.nodes u h
  exact lowBound src low

theorem headerFrame (src : Source w i s ret x) (out : Written w x i s ret o v z)
    (u : Inode) :
    Frame (fun p => Window (inodeAddr u.val).toNat 104 p ∧
      (u.val = fileIndex x o → ¬ Window ((inodeAddr u.val).toNat + 8) 8 p)) x.ram z.ram := by
  apply out.frame.mono
  rintro p ⟨header,keep⟩
  have h := inodeAddr_bounds u.isLt
  have b : fileIndex x o < 256 := out.reg.bound
  have st := (src.area.deep src.deep).lo
  have bytes : FsRun.Metadata p := .inr (by unfold Window at header; omega)
  refine ⟨⟨src.area.meta x (FsRun.TableBytes.records (.inl bytes)).2,
    SlotModel.DwordCompare.Write.outsideOffset.tables o (.inl bytes)⟩,?_⟩
  unfold SlotModel.ColdGuardWrite.outside SlotModel.ColdGuardWrite.offPool
    SlotModel.HighCopy.PoolLog Window
  unfold Window at header keep
  rw [inodeAddr_toNat b]
  rw [inodeAddr_toNat u.isLt] at header keep
  omega

theorem writtenId (src : Source w i s ret x) (out : Written w x i s ret o v z)
    (u : Inode) : inoId z.ram u.val = inoId x.ram u.val := by
  have := inodeAddr_bounds u.isLt
  apply (headerFrame src out u).load
  exact ⟨by omega,by omega,fun _ lo hi =>
    ⟨by unfold Window; omega,fun _ => by unfold Window; omega⟩⟩

theorem writtenBound (src : Source w i s ret x) (out : Written w x i s ret o v z)
    (limit : Limit (filePos x.ram o) v) (k : Description)
    (prev : (position x.ram k).toNat < 2^63) : (position z.ram k).toNat < 2^63 := by
  by_cases chosen : k = o
  · subst k
    rw [out.pos]
    exact limit.position prev src.tables.boot.fs out.reg.bound
  have off := ofileAddr_bounds k.isLt
  have diff : k.val ≠ o.val := fun eq => chosen (Fin.ext eq)
  have pos : position z.ram k = position x.ram k := by
    apply out.frame.load
    refine Inside.plus (k := 16) (by omega) (by omega) ?_
    intro p lo hi
    refine ⟨⟨src.area.meta x (by unfold SlotModel.DwordCompare.Write.belowBuffer; omega),?_⟩,
      SlotModel.ColdGuardWrite.outside.ofile (src.area.deep src.deep) out.reg.bound k
        (by unfold Window; omega)⟩
    unfold outsideOffset Window
    have := ofileAddr_toNat k.isLt
    rw [ofileAddr_toNat o.isLt]
    omega
  rw [pos]
  exact prev

theorem writtenTables (src : Source w i s ret x) (old : Regular.Tables x.ram)
    (out : Written w x i s ret o v z) (limit : Limit (filePos x.ram o) v) :
    Regular.Tables z.ram := by
  have mode (u : Inode) : inoMode z.ram u.val = inoMode x.ram u.val := by
    have := inodeAddr_bounds u.isLt
    apply (headerFrame src out u).load
    exact Inside.plus (k := 16) (by omega) (by omega)
      fun _ lo hi => ⟨by unfold Window; omega,fun _ => by unfold Window; omega⟩
  refine rowsOf old out.channels mode ?_ ?_
  · intro u active
    have := inodeAddr_bounds u.isLt
    unfold Regular.Node
    rw [mode u]
    by_cases selected : u.val = fileIndex x o
    · obtain ⟨d,_,slot⟩ := out.reg.slot
      have live := src.tables.balanced.holds i d o ((FsRun.slot_read _ _ _).symm.trans slot)
      have busy : (openFile x.ram o).refs ≠ 0 := by
        rw [FsRecovery.file_refs]
        exact fun zero => live (UInt32.toNat_inj.mp zero)
      exact .inl (((old.rows o busy u selected.symm).1 out.reg.tag).1)
    have size : inoSize z.ram u.val = inoSize x.ram u.val := by
      apply (headerFrame src out u).load
      exact Inside.plus (k := 8) (by omega) (by omega)
        fun _ lo hi => ⟨by unfold Window; omega,fun same => (selected same).elim⟩
    rw [writtenId src out u] at active
    rw [size]
    exact old.nodes u active
  exact writtenBound src out limit

theorem finalTables (src : Source w i s ret x) (old : Regular.Tables x.ram)
    (post : Final w x i s ret z) : Regular.Tables z.ram := by
  rcases post.1 with low | ⟨o,v,out,_,limit⟩
  · exact lowTables src old low
  exact writtenTables src old out limit

variable [Kernel.Proofs.NetworkConfig]

theorem tablesAtResult : Regular.AtResult Regular.Tables MappedAt := by
  intro w e sig b j i n ip t c ent call ans old
  obtain ⟨_,_,_,h,arr,_,_,_,_,_,_,_,z,result,mt,_⟩ := ans
  have start := old.frame arr.records
  obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,rel⟩ := arr
  obtain ⟨_,_,input,_⟩ :=
    RunGuardCold.Fresh.writeEntry call ent.src pre src hist rd kc fresh hd rel
  exact (finalTables input start result).frame
    (mt.direct.mem.mono fun _ hp => ReadByte.input hp)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
