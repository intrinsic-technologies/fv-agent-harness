import Kernel.Proofs.FamilyFilesChmodStore
import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.RunGuardFreshEndAt

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoUid inodeAddr_bounds inodeAddr_toNat fieldAddr_toNat)
open Kernel.Proofs.Direct.FsRun (BootState WorkDir RuntimeTables SameChannels Records)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (BodyKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {m t : Ram} {n : Nat} {i : Fin 16} {x y z c : View}

theorem chmodMutable (h : BootState w m) (uid : memLoad m (fieldAddr i 700) 32 ≠ 0)
    (own : inoUid m n = memLoad m (fieldAddr i 700) 32) : 3 ≤ n := by
  have nz : inoUid m n ≠ 0 := fun e => uid (own.symm.trans e)
  have a : n ≠ 0 := by rintro rfl; exact nz h.key.root_uid
  have b : n ≠ 1 := by rintro rfl; exact nz h.key.dir_uid
  have d : n ≠ 2 := by rintro rfl; exact nz h.key.key_uid
  omega

theorem chmodBoot (h : BootState w m) (hn : n < 256) (ordinary : 3 ≤ n) (arg : Addr) :
    BootState w (chmodUpdate m n arg) := by
  have addr : (inodeAddr n + 16).toNat = (inodeAddr n).toNat + 16 :=
    fieldAddr_toNat hn (c := 16) (by decide)
  have bounds := inodeAddr_bounds hn
  unfold chmodUpdate
  refine ⟨h.fs.store_hdr hn _ addr (by decide) (.inr (.inl (by decide))),
    h.key.store_hdr hn _ addr (by decide) (.inl ordinary),?_,?_⟩
  · unfold Direct.FsRun.WorkIndex
    have bound : (0x4292f0 : Addr).toNat = 0x4292f0 := rfl
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact h.work
  · unfold KernelObjects.Ramfs.poolBase
    have base : (2150400 : Addr).toNat = 2150400 := rfl
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact h.pool

theorem chmodDir (h : WorkDir m) (hn : n < 256) (arg : Addr) :
    WorkDir (chmodUpdate m n arg) := by
  by_cases eq : n = 3
  · subst n
    exact h.chmod (arg.setWidth 32)
  apply h.frame
  have pos : (inodeAddr n + 16).toNat = 0x222ae0 + 8296*n + 16 :=
    (fieldAddr_toNat hn (c := 16) (by decide)).trans (by rw [inodeAddr_toNat hn])
  unfold chmodUpdate
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem chmodFiles (m : Ram) (hn : n < 256) (arg : Addr) :
    Frame Registry.fileBytes m (chmodUpdate m n arg) := by
  have pos : 0x222ae0 ≤ (inodeAddr n + 16).toNat ∧ (inodeAddr n + 16).toNat + 4 ≤ 0x4292e0 :=
    chmodPosition hn
  unfold chmodUpdate
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo _
  have bound := Registry.file_bounds hp
  omega

theorem chmodKeep (m : Ram) (hn : n < 256) (arg : Addr) :
    Frame BodyKeep m (chmodUpdate m n arg) := by
  have pos : 0x222ae0 ≤ (inodeAddr n + 16).toNat ∧ (inodeAddr n + 16).toNat + 4 ≤ 0x4292e0 :=
    chmodPosition hn
  unfold chmodUpdate
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold BodyKeep BootPT.area at hp
  omega

theorem chmodTables (h : RuntimeTables w m) (hn : n < 256) (arg : Addr)
    (uid : memLoad m (fieldAddr i 700) 32 ≠ 0) (own : inoUid m n = memLoad m (fieldAddr i 700) 32)
    (pr : Direct.Present (chmodUpdate m n arg)) : RuntimeTables w (chmodUpdate m n arg) := by
  obtain ⟨fd,bal,ends,_⟩ := Direct.FsRun.file_fields h.files h.balanced h.ends (chmodFiles m hn arg) pr
  exact ⟨chmodBoot h.boot hn (chmodMutable h.boot uid own) arg,chmodDir h.dir hn arg,fd,bal,ends⟩

theorem scratchRecords (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) m t) : Frame Records m t := by
  apply fr.mono
  intro p hp
  refine ⟨hp.input,?_⟩
  unfold Records at hp
  unfold Scratch Window
  omega

theorem scratchKeep (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) m t) :
    Frame (fun p => Inputs p ∧ BodyKeep p) m t := by
  apply fr.mono
  intro p hp
  refine ⟨hp.1,?_⟩
  unfold BodyKeep BootPT.area at hp
  unfold Scratch Window
  omega

structure ChmodAt (w : InitialWorld) (x c : View) : Prop where
  pc : c.pc = 0x200cae
  sp : c.regs[4] = 0x123ff20
  bx : c.regs[3] = x.regs[3]
  stride : c.regs[15] = x.regs[15]
  value : c.regs[0] ≠ KernelObjects.Dispatch.kBlock
  keep : Frame (fun p => Inputs p ∧ BodyKeep p) x.ram c.ram
  files : RuntimeTables w x.ram → RuntimeTables w c.ram
  same : SameChannels x.ram c.ram

theorem ChmodDone.atReturn (pre : ChmodResolved x.regs x.ram y)
    (uid : memLoad x.ram (fieldAddr i 700) 32 ≠ 0) (done : ChmodDone x.regs y.ram i z)
    (mt : Matches z c) (pr : Direct.Present c.ram) : ChmodAt w x c := by
  obtain ⟨r,nb,t,out,write⟩ := done
  have post : Frame Inputs t c.ram := out.ram ▸ mt.mem
  have records := scratchRecords pre.frame
  have role : Inside Records (fieldAddr i 700) 4 := by
    unfold Inside
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩
  have current : memLoad y.ram (fieldAddr i 700) 32 ≠ 0 := by
    rw [records.load (n := 32) role]
    exact uid
  have effect : Frame BodyKeep y.ram t ∧ Frame Registry.fileBytes y.ram t ∧
      (RuntimeTables w y.ram → RuntimeTables w t) := by
    rcases write with rfl | ⟨n,hn,own,rfl⟩
    · exact ⟨.refl _,.refl _,id⟩
    refine ⟨chmodKeep _ hn _,chmodFiles _ hn _,fun h => chmodTables h hn _ current own ?_⟩
    intro p hp
    rw [← post p hp]
    exact pr p hp
  have last : Frame Records t c.ram := post.mono fun _ hp => hp.input
  refine ⟨mt.pc.trans out.pc,by rw [mt.regs]; exact out.sp,by rw [mt.regs]; exact out.bx,
    by rw [mt.regs]; exact out.stride,by rw [mt.regs,out.value]; exact nb,
    (scratchKeep pre.frame).trans ((effect.1.mono fun _ hp => hp.2).trans
      (post.mono fun _ hp => hp.1)),fun h => (effect.2.2 (h.frame records)).frame last,?_⟩
  apply Direct.FsRun.SameChannels.of_files
  exact (records.mono fun _ hp => Direct.FsRun.records_of_files hp).trans
    (effect.2.1.trans (last.mono fun _ hp => Direct.FsRun.records_of_files hp))

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
