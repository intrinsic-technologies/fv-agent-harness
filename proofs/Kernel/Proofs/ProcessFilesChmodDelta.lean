import Kernel.Proofs.ProcessFilesChmodWords
import Kernel.Proofs.ProcessFilesMkdirDelta

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView.Files (Delta Inode generation contents byte)
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.FamilyFiles (chmodUpdate scratchRecords leafHistory)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n r : Ram} {i : Nat} {arg : Addr}

structure ChmodData (m n : Ram) : Prop where
  id : ∀ u : Inode, inoId m u.val = inoId n u.val
  len : ∀ u : Inode, inoSize m u.val = inoSize n u.val
  blk : ∀ (u : Inode) j, j < 2048 → inoBlk m u.val j = inoBlk n u.val j

theorem ChmodData.trans (a : ChmodData m n) (b : ChmodData n r) : ChmodData m r :=
  ⟨fun u => (a.id u).trans (b.id u),fun u => (a.len u).trans (b.len u),
    fun u j hi => (a.blk u j hi).trans (b.blk u j hi)⟩

theorem ChmodData.table (fr : Frame (Window 0x222ae0 0x206800) m n) : ChmodData m n :=
  ⟨fun u => (Fields.table fr u.isLt).id,fun u => Fields.table fr u.isLt 8 64 (by decide),
    fun u _ hi => (Fields.table fr u.isLt).block hi⟩

theorem chmodField (m : Ram) (hi : i < 256) (arg : Addr)
    (u : Inode) (c bits : Nat) (fit : c + bits / 8 ≤ 8296)
    (sep : i ≠ u.val ∨ c + bits / 8 ≤ 16 ∨ 20 ≤ c) :
    memLoad m (inodeAddr u.val + BitVec.ofNat 64 c) bits =
      memLoad (chmodUpdate m i arg) (inodeAddr u.val + BitVec.ofNat 64 c) bits := by
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds u.isLt
  have src : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have dst := fieldAddr_toNat u.isLt (c := c) (by omega)
  unfold chmodUpdate
  refine (load_store_apart m (a := inodeAddr i + 16) (b := inodeAddr u.val + BitVec.ofNat 64 c)
    (n := bits) (l := bits / 8) ((inoMode m i &&& 0xf000) ||| (arg.setWidth 32 &&& 0x1ff))
    (by omega) ?_ (by omega) (Nat.le_refl _)).symm
  exact apart_ino hi u.isLt src dst (by decide) fit (by omega)

theorem ChmodData.update (hi : i < 256) : ChmodData m (chmodUpdate m i arg) := by
  have same := chmodField m hi arg
  refine ⟨?_,fun u => same u 8 64 (by decide) (.inr (by decide)),?_⟩
  · intro u
    have eq := same u 0 64 (by decide) (.inr (by decide))
    rw [BitVec.add_zero] at eq
    exact eq
  intro u j hj
  have eq := same u (104 + 4 * j) 32 (by omega) (by omega)
  unfold inodeAddr at eq
  rw [← BitVec.ofNat_add,← Nat.add_assoc] at eq
  exact eq

theorem ChmodData.delta {x y : PlatformState} {p : Fin 16}
    (data : ChmodData x.cpu.external y.cpu.external)
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) :
    Delta x y p := by
  intro u _
  have eq : generation y.cpu.external u = generation x.cpu.external u := by
    rw [generation_read,generation_read,data.id u]
  refine ⟨fun ch => (ch eq).elim,fun _ ch => (ch ?_).elim⟩
  apply List.ext_getElem
  · simp only [contents,List.length_ofFn,size_read,data.len u]
  intro pos _ lt
  rw [contents,List.length_ofFn,size_read] at lt
  have limit := fs.size u.val u.isLt
  have idx : pos / 4096 < 2048 := by omega
  simp only [contents,List.getElem_ofFn,byte,block_read _ u idx,← data.blk u _ idx]
  split
  · rfl
  · unfold ramReadByte
    exact congrArg (fun v : Option UInt8 => v.getD 0)
      (pool _ (poolAddress (pos := pos) (fs.blk _ _ u.isLt idx)))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {p : Fin 16} {j t : Nat} {ip : Addr} {Q : View → Prop}

variable [Kernel.Proofs.NetworkConfig]

theorem ChmodAt.delta (out : ChmodAt Q w e sig b j p ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p) :
    Delta (traceWith e sig b j) c p := by
  obtain ⟨_,_,_,_,h,arr,path,y,z,pre,_,result,mt⟩ := out
  have world := ent.here.boot.1
  have initial : Frame c6iMetalLayout.ramfsPool.contains
      (traceWith e sig b j).cpu.external (traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have pool : Frame c6iMetalLayout.ramfsPool.contains h.cpu.external c.cpu.external := by
    apply path.fold (fun _ x => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external x.cpu.external)
      (.refl _)
    rintro _ _ _ _ prev _ (leaf | tick)
    · exact prev.trans ((SlotModel.ClockRow.checkedOutside (leafHistory leaf).1.kernel).mono
        fun _ hp => poolOutside world hp)
    exact prev.trans (pathPool world tick.1)
  refine ChmodData.delta ?_ ent.src.resources.tables.boot.fs (initial.trans (arr.pool.trans pool))
  have first : ChmodData (traceWith e sig b j).cpu.external y.ram := by
    apply ChmodData.table
    refine (arr.scalar.tables.mono ?_).trans ((scratchRecords pre.frame).mono ?_)
    · intro _ hp
      exact .inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩)
    intro _ hp
    exact FsRun.TableBytes.records (.inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩))
  have last : ChmodData z.ram c.cpu.external := .table (mt.mem.mono fun _ hp => inodeInput hp)
  rcases result with ⟨_,_,back⟩ | ⟨_,_,_,hi,_,back⟩
  · rw [back.ram] at last
    exact first.trans last
  rw [back.ram] at last
  exact first.trans ((ChmodData.update hi).trans last)

end Kernel.Proofs.Direct.ProcessFiles
