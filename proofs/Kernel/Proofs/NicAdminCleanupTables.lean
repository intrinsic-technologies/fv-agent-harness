import Kernel.Proofs.RunGuardRecurringReject
import Kernel.Proofs.ProcessRunActiveExit
import Kernel.Proofs.ProcessRunOrphans
import Kernel.Proofs.RoleLoaderMapFrame
import Kernel.Proofs.FsRecoveryCloseRuntime
import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.PrepCopyPipeTables
import Kernel.Proofs.UserFaultUnmapFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.CleanupTables
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun (Released OrphanEntry exit_room drop_frame drop_secret outsideDrop
  closeRam close_frame dropCwd)
open SlotModel.FaultDispatch (ExitStack OffExit)
open FsRun (RuntimeTables TableBytes)
open PrepCopy.Pipe (tableByte FixedRows)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z u d : PlatformState} {i : Fin 16} {p a ret : Addr} {k l : Nat}

omit [Kernel.Proofs.NetworkConfig] in
open X86Proofs.Refine Kernel.Proofs.SymbolRegions in
theorem inode_frame {words c : Nat} {m n : Ram} {s bp : Addr}
    (h : FsRecovery.Inode.Effects words c m s bp n) (hi : c < 256)
    (st : FsRecovery.Inode.Stack s) :
    Frame (fun q => (q.toNat < (s-8).toNat ∨ s.toNat ≤ q.toNat) ∧
      ¬ Window (0x222ae0 + 8296*c) 8296 q ∧ ¬ Window 0x429300 0x200000 q) m n := by
  rintro q ⟨hs,hin,hbm⟩
  have b := KernelObjects.Ramfs.inodeAddr_toNat hi
  have pr := st.prev
  unfold FsRecovery.Inode.Stack at st
  unfold Window at hin hbm
  apply (FsRecovery.Inode.saved_frame st m bp |>.trans_append h.writes).outside
  simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tableBytes_cases (hp : TableBytes p) :
    Window 0x20d000 8 p ∨ (0x211d60 ≤ p.toNat ∧ p.toNat < 0x629300) ∨
      ∃ v : Fin 16, Window (0x20d210 + 912*v.val + 776) 128 p := by
  rcases hp with (h|h) | ⟨v,h⟩ | ⟨j,h⟩ | ⟨q,h⟩
  · exact .inl h
  · exact .inr (.inl ⟨by omega,h.2⟩)
  · exact .inr (.inr ⟨v,h⟩)
  · have := j.isLt
    unfold Window at h
    exact .inr (.inl ⟨by omega,by omega⟩)
  · have := q.isLt
    unfold Window at h
    exact .inr (.inl ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem released {x v : View} (ha : ExitStack a) (h : Released x i a ret v)
    (rt : RuntimeTables w x.ram) : RuntimeTables w v.ram := by
  obtain ⟨y,handles,small,dir⟩ := h.trace
  have room := exit_room ha
  have st := SlotModel.FsRecovery.Close.Room.next (n := 72) room
  have ist := st.inode (by decide)
  have stack := (room.inode (by decide)).prev
  have prev := ist.prev
  have := ha.lo
  have := ha.hi
  have := i.isLt
  have r0 : RuntimeTables w (closeRam x a) :=
    rt.frame ((close_frame ha x).mono fun q hq => by
      unfold FsRun.Records at hq
      unfold Window
      omega)
  have r1 : RuntimeTables w y.ram := handles.effect.runtime st r0
  obtain ⟨t,ht⟩ : ∃ t, t = memStore y.ram (ProcessRun.fieldAddr i 724) 0#32 := ⟨_,rfl⟩
  have base := ProcessRun.field_nat i (off := 724) (by decide)
  have r2 : RuntimeTables w t := by
    rw [ht]
    refine r1.fields ?_ (fun q _ _ hq => memStore_isSome _ _ _ _ hq)
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq lo hi
    rcases tableBytes_cases hq with h | h | ⟨v,h⟩
    · unfold Window at h
      omega
    · omega
    · have := v.isLt
      have := i.isLt
      unfold Window at h
      omega
  have ref := KernelObjects.Proc.inodeRefs_toNat small
  have hdrop : dropCwd y.ram i a = memStore (memStore t (KernelObjects.Proc.inodeRefs (SlotModel.ProcessRun.cwd y.ram i))
      (memLoad t (KernelObjects.Proc.inodeRefs (SlotModel.ProcessRun.cwd y.ram i)) 32 - 1)) (a-8) 0x200fbd#64 := by
    rw [ht]
    rfl
  have dfr : Frame tableByte t (dropCwd y.ram i a) := by
    rw [hdrop]
    refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_) (by omega) ?_
    all_goals
      intro q hq lo hi
      unfold tableByte at hq
      omega
  have eff := dir.effect
  have ifr := inode_frame eff small ist
  have fr : Frame tableByte t v.ram := by
    refine dfr.trans (ifr.mono fun q hq => ?_)
    unfold tableByte at hq
    unfold Window
    refine ⟨?_,?_,?_⟩ <;> omega
  have present : ∀ q, (peek t q).isSome → (peek v.ram q).isSome := by
    intro q hq
    have hd : (peek (dropCwd y.ram i a) q).isSome := by
      rw [hdrop]
      exact memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hq)
    exact eff.writes.present q (memStore_isSome _ _ _ _ hd)
  have rows : FixedRows 0 t v.ram := fr.mono fun _ hq => hq.1
  have rows1 : FixedRows 1 t v.ram := fr.mono fun _ hq => hq.1
  have tables := rows.tables r2.files present (by
    intro used
    obtain ⟨hd,ct⟩ := rows1.other 0 (by decide)
    rw [hd,ct]
    have bd := r2.files.pipes 0 used
    rw [PrepCopy.Pipe.header_read] at bd
    exact ⟨bd.1,bd.2.1⟩)
  have yfr : Frame (fun q => q.toNat < 0x20d210 ∨ Window 0x4292f0 4 q) y.ram v.ram := by
    refine ((drop_frame room small).mono fun q hq => ?_).trans (ifr.mono fun q hq => ?_)
    · unfold outsideDrop Window
      unfold Window at hq
      refine ⟨?_,?_,?_⟩ <;> omega
    · unfold Window at hq ⊢
      refine ⟨?_,?_,?_⟩ <;> omega
  have pool : KernelObjects.Ramfs.poolBase v.ram = KernelObjects.Ramfs.poolBase y.ram := by
    unfold KernelObjects.Ramfs.poolBase
    apply yfr.load
    refine ⟨by decide,by decide,fun q _ hi => .inl ?_⟩
    change q.toNat < 0x20d000 + 8 at hi
    omega
  have work : FsRun.WorkIndex v.ram := r1.boot.work.frame (yfr.mono fun _ hq => .inr hq)
  have wd1 : FsRun.WorkDir (dropCwd y.ram i a) :=
    r1.dir.frame ((drop_frame room small).mono fun q hq => by
      unfold outsideDrop Window
      unfold Window at hq
      refine ⟨?_,?_,?_⟩ <;> omega)
  have wd : FsRun.WorkDir v.ram := by
    by_cases c3 : (SlotModel.ProcessRun.cwd y.ram i).toNat = 3
    · have links : KernelObjects.Ramfs.inoNlink (dropCwd y.ram i a)
          (SlotModel.ProcessRun.cwd y.ram i).toNat ≠ 0 := by
        rw [c3,wd1.nlink]
        decide
      have same := eff.linked small ist links
      rw [same]
      unfold FsRecovery.Inode.saved
      refine wd1.frame (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
      intro q hq lo hi
      unfold Window at hq
      omega
    · refine wd1.frame (ifr.mono fun q hq => ?_)
      unfold Window at hq ⊢
      refine ⟨?_,?_,?_⟩ <;> omega
  exact ⟨⟨eff.inv,eff.secret _ _ (drop_secret room small r1.boot.key),work,pool.trans r1.boot.pool⟩,
    wd,tables,rows.balanced r2.balanced,rows.ends r2.ends⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem tableBytes_offExit (ha : ExitStack a) (hp : TableBytes p) : OffExit i a p := by
  have b16 := ha.bottom
  have := ha.lo
  have := ha.hi
  have r := FsRun.TableBytes.records hp
  unfold FsRun.Records at r
  have cnt := UserMap.count_nat i
  have := i.isLt
  have keep := RoleLoader.ImageKeep.low (i := i) (p := p) (.inl (by omega)) (by
    rw [cnt]
    unfold Window
    rcases tableBytes_cases hp with h | h | ⟨v,h⟩
    · unfold Window at h; omega
    · omega
    · have := v.isLt; unfold Window at h; omega)
  refine ⟨FsRun.Records.input (FsRun.TableBytes.records hp),?_,keep.2.1,keep.2.2.1,?_,?_⟩
  all_goals
    unfold Window
    rcases tableBytes_cases hp with h | h | ⟨v,h⟩
    · unfold Window at h; omega
    · omega
    · have := v.isLt; unfold Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tableBytes_orphan (hp : TableBytes p) : SlotModel.ProcessRun.Orphan.fixed i p := by
  have := i.isLt
  refine ⟨fun t => ?_,?_⟩
  · have := t.isLt
    unfold Window
    rcases tableBytes_cases hp with h | h | ⟨v,h⟩
    · unfold Window at h; omega
    · omega
    · have := v.isLt; unfold Window at h; omega
  · unfold Window
    rcases tableBytes_cases hp with h | h | ⟨v,h⟩
    · unfold Window at h; omega
    · omega
    · have := v.isLt; unfold Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem tableBytes_restore (hp : TableBytes p) : SlotModel.Schedule.OutsideRestore i p := by
  have := i.isLt
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Schedule.stackTF Window
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  rcases tableBytes_cases hp with h | h | ⟨v,h⟩
  · unfold Window at h; omega
  · omega
  · have := v.isLt; unfold Window at h; omega

theorem reject (ex : RejectedExit w e sig b i ret k x l y)
    (rt : RuntimeTables w x.cpu.external) : RuntimeTables w y.cpu.external := by
  obtain ⟨z,bad,mt⟩ := ex.restore
  have fr : Frame TableBytes x.cpu.external y.cpu.external :=
    (rejectFrame bad mt).mono fun _ hp => ⟨FsRun.TableBytes.records hp,tableBytes_restore hp⟩
  refine rt.fields fr fun q lo hi _ => ex.selected.ready.present q ?_
  exact FsRun.Records.input ⟨by omega,by omega⟩

theorem orphanEntry (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (rt : RuntimeTables w y.cpu.external) : RuntimeTables w z.cpu.external := by
  obtain ⟨c,atc,clean⟩ := entry.cleanup
  obtain ⟨v,rel,mt⟩ := atc.release
  have r1 := released ha rel rt
  have fr : Frame TableBytes v.ram z.cpu.external :=
    (mt.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
      (clean.effect.frame.mono fun _ hp => tableBytes_offExit ha hp)
  refine r1.fields fr fun q lo hi _ => entry.machine.ready.present q ?_
  exact FsRun.Records.input ⟨by omega,by omega⟩

theorem orphanReturn {code : BitVec 32}
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (pop : Frame Inputs u.cpu.external d.cpu.external) (rd : SlotModel.Ready w e d)
    (rt : RuntimeTables w z.cpu.external) : RuntimeTables w d.cpu.external := by
  have fr : Frame TableBytes z.cpu.external d.cpu.external :=
    (((SlotModel.ProcessRun.Orphan.result_fixed z.cpu.external i code).mono
      fun _ hp => tableBytes_orphan hp).trans
      (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))).trans
      (pop.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp))
  refine rt.fields fr fun q lo hi _ => rd.present q ?_
  exact FsRun.Records.input ⟨by omega,by omega⟩

theorem atCleanup {s : Fin 16} {c : PlatformState} (ha : ExitStack a) (h : SlotModel.ProcessRun.AtCleanup w e s i a ret b c)
    (rt : RuntimeTables w b.cpu.external) : RuntimeTables w c.cpu.external := by
  obtain ⟨v,rel,mt⟩ := h.release
  exact (released ha rel rt).frame (mt.mem.mono fun _ hp => FsRun.Records.input hp)

theorem visit {s : Fin 16} {j : Nat} {c : PlatformState} (ha : ExitStack a)
    (h : SlotModel.ReleaseVisit w e sig s i a ret k b j c)
    (rt : RuntimeTables w b.cpu.external) : RuntimeTables w c.cpu.external :=
  atCleanup ha h.entry rt

omit [Kernel.Proofs.NetworkConfig] in
theorem tick {m n : Ram} (rt : RuntimeTables w m) (files : Frame Kernel.Proofs.Registry.fileBytes m n)
    (md : Frame FsRun.Metadata m n) (present : Direct.Present n) : RuntimeTables w n := by
  refine rt.fields (fun q hq => ?_) fun q lo hi _ => present q (FsRun.Records.input ⟨by omega,by omega⟩)
  rcases hq with hm | ⟨v,h⟩ | ⟨j,h⟩ | ⟨r,h⟩
  · exact md q hm
  · exact files q (by unfold Kernel.Proofs.Registry.fileBytes; exact Or.inl ⟨v,h⟩)
  · have := j.isLt
    unfold Window at h
    exact files q (by unfold Kernel.Proofs.Registry.fileBytes; exact Or.inr ⟨by omega,by omega⟩)
  · have := r.isLt
    unfold Window at h
    exact files q (by unfold Kernel.Proofs.Registry.fileBytes; exact Or.inr ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.RunGuardCold.CleanupTables
