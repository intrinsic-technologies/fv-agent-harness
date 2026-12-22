import Kernel.Proofs.ProcessFileRegularCount
import Kernel.Proofs.ProcessFileRegularSchedule
import Kernel.Proofs.ProcessFileRegularPark

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open SlotModel.SysTransition (OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def active (m : Ram) (i : Fin 16) : Prop :=
  SlotModel.Schedule.stateWord m i = 1 ∨ SlotModel.Schedule.stateWord m i = 2

theorem sameDirs {m r : Ram} (live : ∀ i, active r i ↔ active m i)
    (cwd : ∀ i, SlotModel.ProcessRun.cwd r i = SlotModel.ProcessRun.cwd m i)
    (u : Inode) : dir r u = dir m u := by
  funext i
  have iff := live i
  unfold active at iff
  simp only [dir,iff,cwd]

theorem sameDescriptions {m r : Ram}
    (rows : ∀ k : Description, ((openFile r k).refs = 0 ↔ (openFile m k).refs = 0) ∧
      (openFile r k).kind = (openFile m k).kind ∧ (openFile r k).obj = (openFile m k).obj)
    (u : Inode) : desc r u = desc m u := by
  funext k
  obtain ⟨zero,kind,obj⟩ := rows k
  rw [Kernel.Proofs.Registry.file_kind,Kernel.Proofs.Registry.file_kind] at kind
  rw [Kernel.Proofs.Registry.file_obj,Kernel.Proofs.Registry.file_obj] at obj
  have tag : ofKind r k.val = ofKind m k.val := BitVec.eq_of_toNat_eq kind
  simp only [desc,ne_eq,zero,tag,obj]

theorem kept {m r : Ram} (old : account m)
    (ids : ∀ j, j < 256 → inoId r j = inoId m j)
    (refs : ∀ j, j < 256 → inoRefs r j = inoRefs m j)
    (files : ∀ u, desc r u = desc m u)
    (dirs : ∀ u, dir r u = dir m u) : account r := by
  refine ⟨?_,?_⟩
  · rw [ids 0 (by decide)]
    exact old.1
  intro u hi
  have eq : count r u = count m u := by unfold count; rw [files u,dirs u]
  rw [ids _ u.isLt,refs _ u.isLt,eq]
  exact old.2 u hi

def fields (p : Addr) : Prop :=
  (0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e0) ∨
  (∃ k : Description, Window (0x211d60 + 24*k.val) 12 p) ∨
  (∃ i : Fin 16, Window (0x20d210 + 912*i.val + 724) 4 p)

theorem keptFields {m r : Ram} (old : account m) (fr : Frame fields m r)
    (live : ∀ i, active r i ↔ active m i) : account r := by
  apply kept old
  · intro j hj
    unfold inoId
    apply fr.load
    unfold Inside
    rw [inodeAddr_toNat hj]
    exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩
  · intro j hj
    unfold inoRefs
    apply fr.load
    unfold Inside
    have addr : (inodeAddr j + 32).toNat = (inodeAddr j).toNat + 32 :=
      fieldAddr_toNat hj (c := 32) (by decide)
    rw [addr,inodeAddr_toNat hj]
    exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩
  · intro u
    funext k
    have base : (ofileAddr k.val).toNat = 0x211d60 + 24*k.val := FsRun.file_nat k.isLt
    have span : Inside fields (ofileAddr k.val) 12 := by
      refine ⟨by omega,by omega,?_⟩
      intro p lo hi
      exact .inr (.inl ⟨k,by unfold Window; omega⟩)
    have refs : (openFile r k).refs = (openFile m k).refs := by
      rw [FsRecovery.file_refs,FsRecovery.file_refs]
      exact congrArg UInt32.toNat
        (LoaderSpan.word32 fr (ofileAddr k.val) (fun j h => span.byte j (by omega)))
    have kind : ofKind r k.val = ofKind m k.val :=
      fr.load (n := 32) (span.sub 4 4 (by decide))
    have obj : ofObj r k.val = ofObj m k.val :=
      fr.load (n := 32) (span.sub 8 4 (by decide))
    simp only [desc,refs,kind,obj]
  · apply sameDirs live
    intro i
    unfold SlotModel.ProcessRun.cwd
    apply fr.load
    unfold Inside
    rw [ProcessRun.field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ l h => .inr (.inr ⟨i,l,h⟩)⟩

def support (p : Addr) := fields p ∨
  ∃ i : Fin 16, Window (0x20d210 + 912*i.val + 688) 4 p

theorem inside {p : Addr} (hit : support p) :
    0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x629300 := by
  rcases hit with (inode | ⟨k,row⟩ | ⟨i,cwd⟩) | ⟨i,state⟩
  · omega
  · unfold Window at row; omega
  · unfold Window at cwd; omega
  · unfold Window at state; omega

theorem stable {m r : Ram} (fr : Frame support m r) (old : account m) : account r := by
  apply keptFields old (fr.mono fun _ h => .inl h)
  intro i
  have same : SlotModel.Schedule.stateWord r i = SlotModel.Schedule.stateWord m i := by
    unfold SlotModel.Schedule.stateWord
    apply fr.load
    unfold Inside
    rw [ProcessRun.field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ l h => .inr ⟨i,l,h⟩⟩
  unfold active
  rw [same]

theorem framed : Framed account := by
  intro m r fr
  apply stable
  exact fr.mono fun p hp => ⟨by have := inside hp; omega,(inside hp).2⟩

theorem reply : ReplyFrame account := by
  intro i m r fr
  apply stable
  apply fr.mono
  intro p hp
  have := inside hp
  refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_⟩
  unfold SlotModel.SysTransition.OutsideCall Schedule.OutsideTF Window
  rw [Schedule.procTF_nat]
  rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · omega
  · unfold Window at row; omega
  · unfold Window at cwd; by_cases h : v.val < i.val <;> omega
  · unfold Window at state; by_cases h : v.val < i.val <;> omega

theorem switched {m r : Ram} {v : Fin 16}
    (fr : Frame (SlotModel.Schedule.WakeOutside v) m r)
    (status : active r v ↔ active m v) (old : account m) : account r := by
  apply keptFields old
  · apply fr.mono
    intro p hp
    have := inside (p := p) (.inl hp)
    refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_⟩
    have := SlotModel.SysTransition.rax_nat v
    have := ProcessRun.field_nat v (off := 688) (by decide)
    unfold Window
    rcases hp with inode | ⟨k,row⟩ | ⟨i,cwd⟩
    · omega
    · unfold Window at row; omega
    · unfold Window at cwd; by_cases h : i.val < v.val <;> omega
  intro i
  by_cases eq : i = v
  · subst i; exact status
  have same : SlotModel.Schedule.stateWord r i = SlotModel.Schedule.stateWord m i :=
    (RunGuardCold.ParkWake.other fr eq).state
  unfold active
  rw [same]

theorem keepCall {i : Fin 16} {m n : Ram}
    (fr : Frame (fun p => FsRun.Records p ∧ OutsideCall i p) m n) (old : account m) :
    account n := by
  refine stable ?_ old
  apply fr.mono
  intro p hp
  have := inside hp
  refine ⟨⟨by omega,by omega⟩,?_⟩
  unfold OutsideCall Schedule.OutsideTF Window
  rw [Schedule.procTF_nat]
  rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · omega
  · unfold Window at row
    omega
  · unfold Window at cwd
    by_cases h : v.val < i.val <;> omega
  · unfold Window at state
    by_cases h : v.val < i.val <;> omega

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
