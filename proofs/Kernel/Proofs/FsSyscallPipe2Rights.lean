import Kernel.Proofs.FsSyscallPipe2Channels

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Channels Owners number fileKind object
  SkipsExec marked channels_of_rights allocate KeepsPipe)
open Kernel.Proofs.Direct.ProcessRun (Roles)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (file_index file_fields active_used)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {t : TraceStates} {k l : Nat} {owner : Owners}
  {i qp : Fin 16} {f0 f1 : Fin 32} {j1 j2 : Fin 128}

theorem pipe2Rights
    (slots : ∀ (q : Fin 16) (f : Fin 32), ¬ (q = i ∧ (f = f0 ∨ f = f1)) →
      number (t l).cpu.external q f ≠ 0 →
      ramReadU16 (t l).cpu.external (fdAddr lm q f) = ramReadU16 (t k).cpu.external (fdAddr lm q f) ∧
      ramReadU32 (t l).cpu.external (fdAddr lm q f) = ramReadU32 (t k).cpu.external (fdAddr lm q f))
    (files : ∀ j : Fin 128, j ≠ j1 → j ≠ j2 → (openFile (t l).cpu.external j).refs ≠ 0 →
      (openFile (t k).cpu.external j).refs ≠ 0 ∧
      (openFile (t l).cpu.external j).kind = (openFile (t k).cpu.external j).kind ∧
      (openFile (t l).cpu.external j).obj = (openFile (t k).cpu.external j).obj)
    (new0 : number (t l).cpu.external i f0 = j1.val + 1)
    (new1 : number (t l).cpu.external i f1 = j2.val + 1)
    (row1 : (openFile (t l).cpu.external j1).obj = qp.val)
    (row2 : (openFile (t l).cpu.external j2).obj = qp.val)
    (rt : RuntimeTables w (t l).cpu.external) (rtk : RuntimeTables w (t k).cpu.external)
    (ch : Channels t k owner) (seen : ∃ u ≤ k, (t u).cpu.CPL = 3)
    (le : k ≤ l)
    (free : ramReadU32 (t k).cpu.external (pipeAddr lm qp.val) = 0)
    (zero1 : (openFile (t k).cpu.external j1).refs = 0)
    (zero2 : (openFile (t k).cpu.external j2).refs = 0)
    (prior : ∀ q, live lm (t l) q → live lm (t k) q) (roles : Roles t l)
    (skip : ∀ q d, number (t l).cpu.external q d ≠ 0 →
      marked (ramReadU32 (t l).cpu.external (fdAddr lm q d)) → SkipsExec t k l q)
    (keep : ∀ p, bootPipe lm t k p → KeepsPipe t k l p) :
    Channels t l (allocate owner qp.val i) := by
  apply channels_of_rights rt.balanced
  · intro q f
    have bound := rt.files.slots q f
    rw [Direct.FsRun.slot_read] at bound
    exact bound
  intro q f alive
  dsimp only
  intro nz pipe
  by_cases e : q = i ∧ (f = f0 ∨ f = f1)
  · obtain ⟨rfl,hf⟩ := e
    have obj : object (t l).cpu.external (number (t l).cpu.external q f) = qp.val := by
      rcases hf with rfl | rfl
      · rw [new0]
        exact (file_fields (t l).cpu.external j1 rfl).2.symm.trans row1
      · rw [new1]
        exact (file_fields (t l).cpu.external j2 rfl).2.symm.trans row2
    rw [obj]
    refine .inr ⟨fun h => ?_,ite_eq_left rfl⟩
    obtain ⟨_,_,lo,_,used⟩ := Direct.FsRun.boot_prior seen le h
    have busy := used k lo (Nat.le_refl _)
    rw [free] at busy
    exact absurd busy (by decide)
  obtain ⟨lo,word⟩ := slots q f e nz
  have eq : number (t k).cpu.external q f = number (t l).cpu.external q f :=
    congrArg UInt16.toNat lo.symm
  have nzk : number (t k).cpu.external q f ≠ 0 := by rw [eq]; exact nz
  obtain ⟨j,idx⟩ := file_index rt nz
  have idxk : number (t k).cpu.external q f = j.val + 1 := eq.trans idx
  have liveL := Direct.FsRun.active_refs rt.balanced (i := q) (fd := f) (j := j)
    (by rw [Direct.FsRun.slot_read]; exact idx)
  have liveK := Direct.FsRun.active_refs rtk.balanced (i := q) (fd := f) (j := j)
    (by rw [Direct.FsRun.slot_read]; exact idxk)
  have ne1 : j ≠ j1 := fun h => liveK (h ▸ zero1)
  have ne2 : j ≠ j2 := fun h => liveK (h ▸ zero2)
  obtain ⟨_,kind',obj'⟩ := files j ne1 ne2 liveL
  obtain ⟨a,b⟩ := file_fields (t k).cpu.external j (idx := j.val + 1) rfl
  obtain ⟨c,d⟩ := file_fields (t l).cpu.external j (idx := j.val + 1) rfl
  have kind : fileKind (t k).cpu.external (number (t l).cpu.external q f) =
      fileKind (t l).cpu.external (number (t l).cpu.external q f) := by
    rw [idx,← a,← c]
    exact kind'.symm
  have obj : object (t k).cpu.external (number (t l).cpu.external q f) =
      object (t l).cpu.external (number (t l).cpu.external q f) := by
    rw [idx,← b,← d]
    exact obj'.symm
  have right := ch.right (prior q alive) eq nz kind obj pipe
  rw [← word] at right
  rcases right with ⟨boot,orig,unreplaced,bit,idx',src⟩ | ⟨later,own⟩
  · exact .inl ⟨Direct.FsRun.boot_after boot le (keep _ boot),(roles.boot q alive orig.1).1,
      Direct.FsRun.exec_after unreplaced (skip q f nz bit),bit,idx',src⟩
  have tagK : fileKind (t k).cpu.external (number (t k).cpu.external q f) = 3 ∨
      fileKind (t k).cpu.external (number (t k).cpu.external q f) = 4 := by
    rw [eq,kind]; exact pipe
  have usedK := active_used rtk nzk tagK
  have neq : object (t l).cpu.external (number (t l).cpu.external q f) ≠ qp.val := by
    intro h
    rw [eq,obj,h,free] at usedK
    exact absurd usedK (by decide)
  exact .inr ⟨fun now => later (Direct.FsRun.boot_prior seen le now),(allocate_other neq).trans own⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
