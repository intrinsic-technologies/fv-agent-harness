import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.FsRecoveryForkEndpoints
import Kernel.Proofs.ProcessRunDrop
import Kernel.Proofs.ProcessRunTail

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {m : Ram} {i c : Fin 16} {bp : Addr}

theorem present_store {n : Nat} (pr : Direct.Present m) (a : Addr) (v : BitVec n) :
    Direct.Present (memStore m a v) :=
  fun q hq => memStore_isSome _ _ _ _ (pr q hq)

theorem tables_off_child (q : Addr) (hq : FsRun.TableBytes q) :
    ¬ Window (0x20d210 + 912*c.val + 688) 88 q := by
  have := c.isLt
  intro hw
  unfold Window at hw
  rcases hq with md | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
  · unfold FsRun.Metadata Window at md
    omega
  all_goals
    have := j.isLt
    unfold Window at h
    first | omega | (by_cases e : j.val = c.val <;> omega)

theorem runtime_child {n : Nat} (rt : FsRun.RuntimeTables w m) (a : Addr) (v : BitVec n)
    (lo : 0x20d210 + 912*c.val + 688 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x20d210 + 912*c.val + 776) :
    FsRun.RuntimeTables w (memStore m a v) := by
  refine rt.fields ?_ fun q _ _ h => memStore_isSome _ _ _ _ h
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by have := c.isLt; omega) ?_
  intro q hq l h
  exact tables_off_child (c := c) q hq (by unfold Window; omega)

theorem contextRuntime (rt : FsRun.RuntimeTables w m) :
    FsRun.RuntimeTables w (contextRam m i c) := by
  have := c.isLt
  have f728 := field_nat c (off := 728) (by decide)
  have f736 := field_nat c (off := 736) (by decide)
  have f744 := field_nat c (off := 744) (by decide)
  have f752 := field_nat c (off := 752) (by decide)
  have f768 := field_nat c (off := 768) (by decide)
  unfold contextRam
  repeat' first
    | exact rt
    | (apply runtime_child (c := c) <;> first | omega | skip)

theorem contextPresent (pr : Direct.Present m) : Direct.Present (contextRam m i c) := by
  unfold contextRam
  repeat' first
    | exact pr
    | apply present_store

def cwdKeep (m : Ram) (i c : Fin 16) (q : Addr) : Prop :=
  ¬ Window (0x20d210 + 912*c.val + 724) 4 q ∧
    ¬ Window ((cwd m i).toNat * 8296 + 0x222b00) 4 q ∧ ¬ Window 0x123fee8 8 q

theorem cwdRam_eq : cwdRam m i c =
    memStore (memStore (memStore m (fieldAddr c 724) (cwd m i)) (inodeRefs (cwd m i))
      (memLoad (memStore m (fieldAddr c 724) (cwd m i)) (inodeRefs (cwd m i)) 32 + 1))
      0x123fee8 0x2015b7#64 := rfl

theorem cwdKeep_frame (small : (cwd m i).toNat < 256) :
    Frame (cwdKeep m i c) m (cwdRam m i c) := by
  have base := field_nat c (off := 724) (by decide)
  have ref := inodeRefs_toNat small
  have := c.isLt
  rw [cwdRam_eq]
  refine Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
      (by omega) ?_) (by decide) ?_
  all_goals
    intro q h lo hi
    try simp only [BitVec.reduceToNat] at lo hi
    unfold cwdKeep Window at h
    omega

theorem cwdRuntime (rt : FsRun.RuntimeTables w m) (pr : Direct.Present m)
    (small : (cwd m i).toNat < 256) :
    FsRun.RuntimeTables w (cwdRam m i c) ∧ Direct.Present (cwdRam m i c) := by
  have base := field_nat c (off := 724) (by decide)
  have ref := inodeRefs_toNat small
  have := c.isLt
  have fr := cwdKeep_frame (c := c) small
  have prN : Direct.Present (cwdRam m i c) := by
    rw [cwdRam_eq]
    exact present_store (present_store (present_store pr _ _) _ _) _ _
  have fs : RamfsInv FsRun.poolWords (cwdRam m i c) := by
    rw [cwdRam_eq]
    exact ((rt.boot.fs.store_low _ (by omega)).store_hdr small _ (openRefs_addr small) (by decide)
      (.inr (.inr (by decide)))).store_high _ (by decide) (by decide)
  have key : FsRun.Protected w (cwdRam m i c) := by
    rw [cwdRam_eq]
    exact ((rt.boot.key.store_low _ (by omega)).store_hdr small _ (openRefs_addr small) (by decide)
      (.inr (.inl (by decide)))).store_high _ (by decide) (by decide)
  have work : FsRun.WorkIndex (cwdRam m i c) :=
    rt.boot.work.frame (fr.mono fun q hq => by
      unfold Window at hq
      unfold cwdKeep Window
      refine ⟨?_,?_,?_⟩ <;> omega)
  have pool : poolBase (cwdRam m i c) = poolBase m := by
    unfold poolBase
    apply fr.load
    refine ⟨by decide,by decide,fun q lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold cwdKeep Window
    refine ⟨?_,?_,?_⟩ <;> omega
  have dir : FsRun.WorkDir (cwdRam m i c) :=
    rt.dir.frame (fr.mono fun q hq => by
      unfold Window at hq
      unfold cwdKeep Window
      refine ⟨?_,?_,?_⟩ <;> omega)
  obtain ⟨fds,bal,ends,_⟩ := FsRun.file_fields rt.files rt.balanced rt.ends
    (fr.mono fun q hq => by
      unfold cwdKeep Window
      rcases hq with ⟨j,h⟩ | h
      · have := j.isLt
        unfold Window at h
        refine ⟨?_,?_,?_⟩ <;> first | omega | (by_cases e : j.val = c.val <;> omega)
      · refine ⟨?_,?_,?_⟩ <;> omega) prN
  exact ⟨⟨⟨fs,key,work,pool.trans rt.boot.pool⟩,dir,fds,bal,ends⟩,prN⟩

theorem outputRuntime (rt : FsRun.RuntimeTables w m) (diff : i ≠ c)
    (empty : ∀ f, (ramReadU16 m (fdAddr FsRun.lm c f)).toNat = 0) :
    FsRun.RuntimeTables w (Direct.FsRecovery.Fork.output m bp i c) := by
  have bound := Direct.FsRecovery.bounded_of_tables rt.files i
  obtain ⟨bal,fds⟩ := Direct.FsRecovery.Fork.output_tables diff empty rt.balanced rt.files bp
  have ends := Direct.FsRecovery.Fork.output_ends diff bound empty rt.balanced rt.ends bp
  have fs := RamfsInv.of_agreeOn (Direct.FsRecovery.Fork.output_ramfs diff bound bp) rt.boot.fs
  have key := Direct.FsRecovery.Fork.output_secret diff bound bp rt.boot.key
  have fr := Direct.FsRecovery.Fork.output_frame (bp := bp) diff bound
  have fixed : ∀ q : Addr, (q.toNat < 0x20d210 ∨ (0x222ae0 ≤ q.toNat ∧ q.toNat < 0x123fee0)) →
      Direct.FsRecovery.Fork.Fixed c q := by
    intro q hq
    have := c.isLt
    refine ⟨⟨by omega,fun j hj => by omega⟩,by omega⟩
  have work : FsRun.WorkIndex (Direct.FsRecovery.Fork.output m bp i c) :=
    rt.boot.work.frame (fr.mono fun q hq => fixed q (by unfold Window at hq; omega))
  have pool : poolBase (Direct.FsRecovery.Fork.output m bp i c) = poolBase m := by
    unfold poolBase
    apply fr.load
    refine ⟨by decide,by decide,fun q lo hi => fixed q ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    omega
  have dir : FsRun.WorkDir (Direct.FsRecovery.Fork.output m bp i c) :=
    rt.dir.frame (fr.mono fun q hq => fixed q (by unfold Window at hq; omega))
  exact ⟨⟨fs,key,work,pool.trans rt.boot.pool⟩,dir,fds,bal,ends⟩

theorem publishRuntime (rt : FsRun.RuntimeTables w m) :
    FsRun.RuntimeTables w (publishRam m c) := by
  have f := field_nat c (off := 688) (by decide)
  unfold publishRam
  exact runtime_child (c := c) rt (fieldAddr c 688) (1#32 : BitVec 32) (by omega) (by omega)

theorem tailRuntime (rt : FsRun.RuntimeTables w m) (pr : Direct.Present m) (diff : i ≠ c)
    (small : (cwd m i).toNat < 256)
    (empty : ∀ f, (ramReadU16 m (fdAddr FsRun.lm c f)).toNat = 0) :
    FsRun.RuntimeTables w (tailRam m bp i c) := by
  have r1 := contextRuntime (i := i) (c := c) rt
  have smallC : (cwd (contextRam m i c) i).toNat < 256 := by rw [context_cwd]; exact small
  obtain ⟨r2,_⟩ := cwdRuntime (c := c) r1 (contextPresent pr) smallC
  have files : Frame Registry.fileBytes m (filesRam m i c) := by
    intro q hq
    have := c.isLt
    refine (cwdKeep_frame (c := c) smallC q ?_).trans (context_frame m i c q ?_)
    · rcases hq with ⟨j,h⟩ | h
      · have := j.isLt
        unfold Window at h
        unfold cwdKeep Window
        refine ⟨?_,?_,?_⟩ <;> first | omega | (by_cases e : j.val = c.val <;> omega)
      · unfold cwdKeep Window
        refine ⟨?_,?_,?_⟩ <;> omega
    · rcases hq with ⟨j,h⟩ | h
      · have := j.isLt
        unfold Window at h
        unfold outsideContext Window
        refine ⟨?_,?_⟩ <;> first | omega | (by_cases e : j.val = c.val <;> omega)
      · unfold outsideContext Window
        refine ⟨?_,?_⟩ <;> omega
  have empty' : ∀ f, (ramReadU16 (filesRam m i c) (fdAddr FsRun.lm c f)).toNat = 0 := by
    intro f
    have e := (FsRun.SameChannels.of_files files).fd c f
    rw [FsRun.fd_low]
    first | rw [e] | rw [← e]
    rw [← FsRun.fd_low]
    exact empty f
  exact publishRuntime (outputRuntime r2 diff empty')

end Kernel.Proofs.Direct.SlotModel.ProcessRun
