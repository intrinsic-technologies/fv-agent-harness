import Harness.Proofs.ProcessFileBytesSegments
import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.FsRecoverySliceJoin
import Kernel.Proofs.ProcessFilesWriteLeafSpliceProof
import Kernel.Proofs.ProcessFilesWriteLeafValue
import Kernel.Proofs.ProcessFilesWriteLeafMapped
import Kernel.Proofs.ProcessFileSparseBlocks

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFileBytes
open Harness.Spec.Headline.ToolIO JobChannel.HTTPS.Agent
open JobChannel.Harness.Workspace (splice splice_byte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {x : PlatformState} {p : Slot} {o : Files.Description} {u : Files.Inode}
  {n : Nat} {out data : List UInt8}

theorem VectorPrefix.initial (x : PlatformState) (p : Slot) (o : Files.Description)
    (u : Files.Inode) : VectorPrefix x p o u 0 (Files.contents x.cpu.external u) :=
  ⟨fun _ => rfl,fun h => (Nat.lt_irrefl 0 h).elim,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun h => (Nat.lt_irrefl 0 h).elim⟩

theorem VectorPrefix.append (old : VectorPrefix x p o u n out) (positive : 0 < data.length)
    (sources : ∀ d (hd : d < data.length), VectorByte x p (n+d) data[d]) :
    VectorPrefix x p o u (n+data.length) (splice out (start x o u+n) data) := by
  have previous : out.length = Files.size x.cpu.external u ∧ n = 0 ∨
      out.length = max (Files.size x.cpu.external u) (start x o u + n) ∧ 0 < n := by
    rcases Nat.eq_zero_or_pos n with zero | pos
    · left
      exact ⟨by rw [old.empty zero,Files.contents,List.length_ofFn],zero⟩
    exact .inr ⟨old.size pos,pos⟩
  refine ⟨fun h => by omega,?_,?_,?_⟩
  · intro _
    simp only [splice,List.length_append,List.length_take,List.length_replicate,List.length_drop]
    omega
  · intro d hd
    by_cases earlier : d < n
    · obtain ⟨b,value,source⟩ := old.copied d earlier
      refine ⟨b,?_,source⟩
      rw [splice_byte,ite_eq_left (by omega),ite_eq_right (by omega)]
      exact value
    have index : d-n < data.length := by omega
    refine ⟨data[d-n],?_,?_⟩
    · rw [splice_byte,ite_eq_right (by omega),ite_eq_left (by omega),
        Nat.add_sub_add_left,List.getElem?_eq_getElem index]
    have src := sources (d-n) index
    rwa [Nat.add_sub_of_le (Nat.le_of_not_lt earlier)] at src
  · intro _ k lo hi
    rw [splice_byte,ite_eq_left (by omega)]
    rcases previous with ⟨len,_⟩ | ⟨len,prior⟩
    · rw [ite_eq_left (by omega)]
    rw [ite_eq_right (by omega)]
    exact old.gap prior k lo hi

theorem VectorPrefix.appendOrKeep (old : VectorPrefix x p o u n out)
    (sources : ∀ d (hd : d < data.length), VectorByte x p (n+d) data[d]) :
    VectorPrefix x p o u (n+data.length)
      (if 0 < data.length then splice out (start x o u+n) data else out) := by
  split
  · exact old.append (by assumption) sources
  rename_i none
  rw [show data.length = 0 by omega,Nat.add_zero]
  exact old

section Scalar
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessFiles
open Kernel.Proofs.KernelObjects.Ramfs (MetaAgree ofileAddr ofileAddr_bounds inoSize)
open SlotModel.DwordCompare.Write (Source FileEntry FileDone fileIndex filePos count kbuf outsideOffset)
open SlotModel.DwordCompare.Write (appendFlag position)
open SlotModel.SysSeek (ReadByte rowRead)

variable {w : InitialWorld} {s ret v : Addr} {d : PlatformState} {y z f : View}

theorem stagedVectorBytes (src : Source w p s ret (view d))
    (entry : FileEntry (view d) p s ret o y)
    (tree : UserState.Tree x.cpu.external p)
    (slots : Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotRange p).contains
      x.cpu.external d.cpu.external)
    (tables : Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotTables p).contains
      x.cpu.external d.cpu.external)
    {len : Nat} (bound : len ≤ count (view d).regs[1]) :
    BytesAt x p (view d).regs[2].toNat (WriteLeaf.payload y.ram len) := by
  intro k hk
  have lt : k < len := by simpa only [WriteLeaf.payload,List.length_ofFn] using hk
  obtain ⟨a,hit,eq⟩ := entry.bytes k (Nat.lt_of_lt_of_le lt bound)
  change peek y.ram (kbuf+bump k) = peek d.cpu.external a at eq
  have inside := userByteAddress_in_slot hit
  obtain ⟨byte,read⟩ := Option.isSome_iff_exists.mp (src.backing a inside)
  have initial := (slots a inside).symm.trans read
  refine ⟨true,a,?_,?_⟩
  · have walk : walkUserVa d.cpu.external (c6iMetalLayout.slotPml4 p) ((view d).regs[2].toNat+k) =
        walkUserVa x.cpu.external (c6iMetalLayout.slotPml4 p) ((view d).regs[2].toNat+k) :=
      tree.holds.walk_frame tables _ _ _ _
    unfold userByteAddress
    rw [← walk]
    exact hit
  simp only [WriteLeaf.payload,List.getElem_ofFn,ramReadByte]
  have stored := eq.trans read
  unfold peek at stored
  rw [stored]
  exact initial

theorem vectorElement {pre post : List (Addr × Addr)} {base len : Addr}
    (number : (pre ++ (base,len) :: post).length = x.cpu.GPR[2].toNat)
    (small : (pre ++ (base,len) :: post).length ≤ 16)
    (table : BytesAt x p x.cpu.GPR[6].toNat
      ((pre ++ (base,len) :: post).flatMap fun pair =>
        (Elf.littleEndianBytes pair.1.toNat 8).data.toList ++
        (Elf.littleEndianBytes pair.2.toNat 8).data.toList))
    (full : ∀ pair ∈ pre, pair.2.toNat ≤ 4096)
    (acc : n = (pre.map fun pair => pair.2.toNat).sum)
    (fit : data.length ≤ count len) (copied : BytesAt x p base.toNat data) :
    ∀ j (hj : j < data.length), VectorByte x p (n+j) data[j] := by
  subst n
  intro j hj
  refine ⟨pre,post,base,len,number,small,table,full,Nat.le_add_right _ _,?_,?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact Nat.lt_of_lt_of_le hj fit
  rw [Nat.add_sub_cancel_left]
  exact copied j hj

theorem VectorPrefix.scalar (old : VectorPrefix x p o u n (Files.contents d.cpu.external u))
    (file : Files.File d p x.cpu.GPR[7].toNat o u)
    (pos : (filePos d.cpu.external o).toNat = start x o u + n)
    (blocks : WriteLeaf.Blocks d.cpu.external)
    (report : WriteLeaf.Splice (view d) o v y z)
    (exit : SlotModel.ColdGuardWrite.Exit w y (s-64) (fileIndex (view d) o) v z)
    (done : FileDone (view d) s ret o v z.ram f)
    {m : Ram} (metadata : Kernel.Proofs.Direct.Frame FsRun.Metadata f.ram m)
    (pool : Kernel.Proofs.Direct.Frame c6iMetalLayout.ramfsPool.contains f.ram m)
    (ok : 0 ≤ v.toInt)
    (sources : ∀ j (hj : j < (WriteLeaf.payload y.ram v.toNat).length),
      VectorByte x p (n+j) (WriteLeaf.payload y.ram v.toNat)[j]) :
    VectorPrefix x p o u (n+v.toNat) (Files.contents m u) := by
  have headers : Kernel.Proofs.Direct.Frame FsRun.Metadata z.ram m :=
    (done.frame.mono fun _ hp => outsideOffset.tables o (.inl hp)).trans metadata
  have pages : Kernel.Proofs.Direct.Frame c6iMetalLayout.ramfsPool.contains z.ram m :=
    (done.frame.mono fun _ hp => WriteLeaf.poolOffset o hp).trans pool
  have last := contents_frame exit.state.boot.fs
    (MetaAgree.of_agreeOn (FsRun.metadata_agreement headers)
      (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])) pages u
  have eq := report.2.2 blocks u
  dsimp only at eq
  have target : u.val = fileIndex (view d) o := (object_at file).symm
  have offset : (filePos (view d).ram o).toNat = start x o u + n := pos
  have countEq : (WriteLeaf.payload y.ram v.toNat).length = v.toNat := List.length_ofFn
  have same : 0 < v.toInt ↔ 0 < v.toNat := by
    have := v.isLt
    rw [BitVec.toInt_eq_toNat_cond] at ok ⊢
    split at ok <;> rename_i sign
    · rw [ite_eq_left sign]
      omega
    rw [ite_eq_right sign]
    omega
  have next := old.appendOrKeep (data := WriteLeaf.payload y.ram v.toNat) sources
  rw [countEq] at next
  rw [last,eq,offset]
  by_cases positive : 0 < v.toNat
  · have hit : u.val = fileIndex (view d) o ∧ 0 < v.toInt := ⟨target,same.mpr positive⟩
    rw [ite_eq_left hit]
    rw [ite_eq_left positive] at next
    have len : (Files.contents d.cpu.external u).length = Files.size d.cpu.external u :=
      List.length_ofFn
    rw [splice,len,countEq] at next
    exact next
  rw [ite_eq_right (fun h : u.val = fileIndex (view d) o ∧ 0 < v.toInt =>
    positive (same.mp h.2))]
  rw [ite_eq_right positive] at next
  exact next

theorem VectorPrefix.failed (old : VectorPrefix x p o u n (Files.contents d.cpu.external u))
    (src : Source w p s ret (view d))
    (blocks : WriteLeaf.Blocks d.cpu.external)
    (result : WriteLeaf.Result w (view d) p s ret o WriteLeaf.Splice f)
    {m : Ram} (metadata : Kernel.Proofs.Direct.Frame FsRun.Metadata f.ram m)
    (pool : Kernel.Proofs.Direct.Frame c6iMetalLayout.ramfsPool.contains f.ram m)
    (error : f.regs[0].toInt ≤ 0) :
    VectorPrefix x p o u n (Files.contents m u) := by
  suffices unchanged : Files.contents m u = Files.contents d.cpu.external u by
    rw [unchanged]
    exact old
  have keep (md : Kernel.Proofs.Direct.Frame FsRun.Metadata d.cpu.external f.ram)
      (data : Kernel.Proofs.Direct.Frame c6iMetalLayout.ramfsPool.contains d.cpu.external f.ram) :
      Files.contents m u = Files.contents d.cpu.external u :=
    contents_frame src.tables.boot.fs (MetaAgree.of_agreeOn
      (FsRun.metadata_agreement (md.trans metadata))
      (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])) (data.trans pool) u
  cases result with
  | denied q =>
    have top := src.area.top
    have lo := src.area.lo
    have hi := src.area.hi
    apply keep
    · apply q.frame.mono
      intro a h
      have := (FsRun.TableBytes.records (.inl h)).2
      unfold Window
      omega
    apply q.frame.mono
    intro a h
    have low : 0x100000000 ≤ a.toNat := h.1
    unfold Window
    omega
  | fault _ q =>
    exact keep (q.frame.mono fun _ h =>
      (src.area.meta (view d) (FsRun.TableBytes.records (.inl h)).2).1)
      (q.frame.mono fun _ h => (WriteLeaf.poolBuffer src.area (view d) h).1)
  | @file val a b out _ _ doneRam report done =>
    have headers : Kernel.Proofs.Direct.Frame FsRun.Metadata b.ram m :=
      (done.frame.mono fun _ hp => outsideOffset.tables o (.inl hp)).trans metadata
    have pages : Kernel.Proofs.Direct.Frame c6iMetalLayout.ramfsPool.contains b.ram m :=
      (done.frame.mono fun _ hp => WriteLeaf.poolOffset o hp).trans pool
    rw [contents_frame doneRam.state.boot.fs (MetaAgree.of_agreeOn
      (FsRun.metadata_agreement headers)
      (by simp [Kernel.Proofs.SymbolRegions.ramfsInvSupport])) pages u]
    rw [out.out.ax] at error
    have eq := report.2.2 blocks u
    dsimp only at eq
    rw [ite_eq_right (fun h : u.val = fileIndex (view d) o ∧ 0 < val.toInt =>
      (Int.not_lt.mpr error) h.2)] at eq
    exact eq

private theorem keepAppend (src : Source w p s ret (view d))
    (wr : SlotModel.DwordCompare.Write.Written w (view d) p s ret o v f)
    {m : Ram} (kept : Kernel.Proofs.Direct.Frame ReadByte f.ram m) :
    appendFlag m o = appendFlag d.cpu.external o := by
  have bounds := ofileAddr_bounds o.isLt
  have field : memLoad f.ram (ofileAddr o.val + 13) 8 =
      memLoad d.cpu.external (ofileAddr o.val + 13) 8 := by
    apply wr.frame.load
    refine Inside.plus (k := 13) (by omega) (by omega) ?_
    intro a lo hi
    refine ⟨⟨src.area.meta (view d) (by
      unfold SlotModel.DwordCompare.Write.belowBuffer
      omega),?_⟩,?_⟩
    · unfold outsideOffset Window
      omega
    exact SlotModel.ColdGuardWrite.outside.ofile (src.area.deep src.deep)
      wr.reg.bound o (by unfold Window; omega)
  have after : memLoad m (ofileAddr o.val + 13) 8 = memLoad f.ram (ofileAddr o.val + 13) 8 :=
    rowRead kept o 13 8 (by decide)
  rw [appendFlag,appendFlag,after,field]

theorem VectorPrefix.nextPosition {last : PlatformState}
    (new : VectorPrefix x p o u (n+v.toNat) (Files.contents last.cpu.external u))
    (src : Source w p s ret (view d))
    (file : Files.File d p x.cpu.GPR[7].toNat o u)
    (flag : appendFlag d.cpu.external o = 0 ↔ Files.flags x.cpu.external o &&& 0x400 = 0)
    (pos : (filePos d.cpu.external o).toNat = start x o u + n)
    (wr : SlotModel.DwordCompare.Write.Written w (view d) p s ret o v f)
    (kept : Kernel.Proofs.Direct.Frame ReadByte f.ram last.cpu.external) (ok : 0 ≤ v.toInt) :
    Files.File last p x.cpu.GPR[7].toNat o u ∧
      (appendFlag last.cpu.external o = 0 ↔ Files.flags x.cpu.external o &&& 0x400 = 0) ∧
      (filePos last.cpu.external o).toNat = start x o u + (n + v.toNat) := by
  have same : FsRun.SameChannels d.cpu.external last.cpu.external :=
    wr.channels.trans (FsRun.TableBytes.channels (kept.mono fun _ hp => .inl hp))
  have held : Files.File last p x.cpu.GPR[7].toNat o u := WriteLeaf.fileChannels same file
  have mode := keepAppend src wr kept
  refine ⟨held,by rw [mode]; exact flag,?_⟩
  have endSize (h : 0 < n + v.toNat) :
      Files.size last.cpu.external u =
        max (Files.size x.cpu.external u) (start x o u + (n + v.toNat)) := by
    simpa only [Files.contents,List.length_ofFn] using new.size h
  unfold filePos
  rw [mode]
  split
  · have advanced : position last.cpu.external o = position f.ram o :=
      rowRead kept o 16 64 (by decide)
    have fit : (filePos (view d).ram o).toNat + v.toNat < 2^64 := by
      change (filePos d.cpu.external o).toNat + v.toNat < 2^64
      rcases Nat.eq_zero_or_pos (n + v.toNat) with empty | nonempty
      · have := (filePos d.cpu.external o).isLt
        omega
      have size := endSize nonempty
      rw [size_read] at size
      have := (inoSize last.cpu.external u.val).isLt
      omega
    rw [advanced,wr.pos,WriteLeaf.positionSum _ _ _ ok fit]
    exact (congrArg (fun r => r + v.toNat) pos).trans (Nat.add_assoc _ _ _)
  rename_i app
  have startAt : start x o u = Files.size x.cpu.external u := by
    simp [start,mt flag.mpr app]
  rw [size_at held]
  rcases Nat.eq_zero_or_pos (n + v.toNat) with empty | nonempty
  · have lengths := congrArg List.length (new.empty empty)
    simp only [Files.contents,List.length_ofFn] at lengths
    rw [empty,Nat.add_zero,startAt]
    exact lengths
  rw [endSize nonempty,startAt,Nat.max_eq_right (Nat.le_add_right _ _)]

theorem elementMemory (src : Source w p s ret (view d))
    (wr : SlotModel.DwordCompare.Write.Written w (view d) p s ret o v f) :
    Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotRange p).contains d.cpu.external f.ram ∧
    Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotTables p).contains d.cpu.external f.ram := by
  have safe (a : Addr) (loc : 47 * 2^30 ≤ a.toNat ∨
      (0x1c10000 ≤ a.toNat ∧ a.toNat < 0x2090000)) :
      SlotModel.DwordCompare.Write.fileOutside w (view d) s o a := by
    have area := src.area.hi
    have lower := src.area.lower
    have deep := src.area.deepBase src.deep
    have word := ofileAddr_bounds o.isLt
    have index : fileIndex (view d) o < 256 := wr.reg.bound
    have inode := Kernel.Proofs.KernelObjects.Ramfs.inodeAddr_bounds index
    have base : kbuf.toNat = 0x629980 := rfl
    have length := SlotModel.DwordCompare.Write.countBound (view d).regs[1]
    unfold SlotModel.DwordCompare.Write.fileOutside SlotModel.DwordCompare.Write.fileFrame
      SlotModel.DwordCompare.Write.buffered SlotModel.DwordCompare.Write.spill outsideOffset
      SlotModel.ColdGuardWrite.outside SlotModel.ColdGuardWrite.offPool SlotModel.HighCopy.PoolLog
      Window
    omega
  exact ⟨wr.frame.mono fun a ha => safe a (.inl (UserState.slot_high ha).1),
    wr.frame.mono fun a ha => safe a (.inr (UserState.slot_tables ha))⟩

theorem elementBlocks (src : Source w p s ret (view d))
    (blocks : WriteLeaf.Blocks d.cpu.external)
    (report : WriteLeaf.Splice (view d) o v y z)
    (done : FileDone (view d) s ret o v z.ram f)
    {m : Ram} (metadata : Kernel.Proofs.Direct.Frame FsRun.Metadata f.ram m) :
    WriteLeaf.Blocks m := by
  have rest : Kernel.Proofs.Direct.Frame FsRun.Metadata z.ram m :=
    (done.frame.mono fun _ hp => outsideOffset.tables o (.inl hp)).trans metadata
  exact blocks.moved src.tables.boot.fs ⟨_,.refl _,report.1.after rest⟩

theorem VectorPrefix.advance {last : PlatformState}
    (old : VectorPrefix x p o u n (Files.contents d.cpu.external u))
    (src : Source w p s ret (view d))
    (file : Files.File d p x.cpu.GPR[7].toNat o u)
    (flag : appendFlag d.cpu.external o = 0 ↔ Files.flags x.cpu.external o &&& 0x400 = 0)
    (pos : (filePos d.cpu.external o).toNat = start x o u + n)
    (blocks : WriteLeaf.Blocks d.cpu.external)
    (tree : UserState.Tree x.cpu.external p)
    (slots : Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotRange p).contains
      x.cpu.external d.cpu.external)
    (tables : Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotTables p).contains
      x.cpu.external d.cpu.external)
    (mapped : ∀ {bs : List UInt8}, bs.length ≤ count (view d).regs[1] →
      BytesAt x p (view d).regs[2].toNat bs →
      ∀ j (hj : j < bs.length), VectorByte x p (n+j) bs[j])
    (result : WriteLeaf.Result w (view d) p s ret o WriteLeaf.Splice f)
    (ok : 0 ≤ f.regs[0].toInt)
    (kept : Kernel.Proofs.Direct.Frame ReadByte f.ram last.cpu.external)
    (pool : Kernel.Proofs.Direct.Frame c6iMetalLayout.ramfsPool.contains f.ram last.cpu.external)
    (keepSlot : Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotRange p).contains
      f.ram last.cpu.external)
    (keepTables : Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotTables p).contains
      f.ram last.cpu.external) :
    f.regs[0].toNat ≤ count (view d).regs[1] ∧
    VectorPrefix x p o u (n + f.regs[0].toNat) (Files.contents last.cpu.external u) ∧
    Files.File last p x.cpu.GPR[7].toNat o u ∧
    (appendFlag last.cpu.external o = 0 ↔ Files.flags x.cpu.external o &&& 0x400 = 0) ∧
    (filePos last.cpu.external o).toNat = start x o u + (n + f.regs[0].toNat) ∧
    WriteLeaf.Blocks last.cpu.external ∧
    Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotRange p).contains x.cpu.external last.cpu.external ∧
    Kernel.Proofs.Direct.Frame (c6iMetalLayout.slotTables p).contains x.cpu.external last.cpu.external := by
  cases result with
  | denied q =>
    rw [q.ax] at ok
    exact absurd ok (by decide)
  | fault _ q =>
    rw [q.out.ax] at ok
    exact absurd ok (by decide)
  | @file val a b wr _ entry exit report done =>
    rw [wr.out.ax] at ok ⊢
    have limit := (report.2.1 ok).1
    have bytes := stagedVectorBytes src entry tree slots tables limit
    have data := mapped (bs := WriteLeaf.payload a.ram val.toNat)
      (by rw [WriteLeaf.payload,List.length_ofFn]; exact limit) bytes
    have md : Kernel.Proofs.Direct.Frame FsRun.Metadata f.ram last.cpu.external :=
      kept.mono fun _ h => .inl (.inl h)
    have next := old.scalar file pos blocks report exit done md pool ok data
    obtain ⟨after,mode,offset⟩ := next.nextPosition src file flag pos wr kept ok
    obtain ⟨payload,translation⟩ := elementMemory src wr
    exact ⟨limit,next,after,mode,offset,elementBlocks src blocks report done md,
      slots.trans (payload.trans keepSlot),tables.trans (translation.trans keepTables)⟩

end Scalar

theorem vectorBytesAtCuts (pin : Kernel.Proofs.Direct.pin = Harness.Spec.Runtime.large)
    (payload : VectorPayload) : VectorBytesAtCuts := by
  intro r i t p o u pos cov number hit present
  have pref := payload r cov number hit.entry hit.applied hit.file hit.positive
  have entered := hit.entry
  rw [pin] at entered
  refine ⟨entered,hit.number,hit.applied,hit.positive,o,hit.file,?_⟩
  have atByte : (Files.contents (fsRam r t) u)[pos]? =
      some (Files.byte (fsRam r t) u pos) := by
    rw [List.getElem?_eq_getElem (by rw [Files.contents,List.length_ofFn]; exact present)]
    simp only [Files.contents,List.getElem_ofFn]
  rcases hit.covered with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · obtain ⟨b,atIndex,source⟩ := pref.copied _ hi
    rw [Nat.add_sub_of_le lo] at atIndex
    have vector : (r.state i).cpu.GPR[0] ≠ 1 := by
      intro eq
      unfold nr at number
      rw [eq] at number
      exact (by decide : (1 : BitVec 64).toNat ≠ 3) number
    refine .inl ⟨lo,hi,?_⟩
    rw [ite_eq_right vector,Option.some.inj (atByte.symm.trans atIndex)]
    exact source
  have nonzero : 0 < (r.state t).cpu.GPR[0].toNat := by
    have positive := hit.positive
    rw [BitVec.toInt_eq_toNat_cond] at positive
    split at positive <;> omega
  exact .inr ⟨lo,hi,Option.some.inj (atByte.symm.trans (pref.gap nonzero pos lo hi))⟩

end Harness.Proofs.ProcessToolFiles
