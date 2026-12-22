import Kernel.Proofs.ProcessSetupMkdirWalk
import Kernel.Proofs.ProcessSetupReady
import Kernel.Proofs.FamilyPathsMkdirPlan

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun SlotModel.FsRun.Resolve
open SlotModel.FsRun.Paths (callerUid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {x : PlatformState} {m n : Ram} {p : Addr}

def Metadata (p : Addr) : Prop := 0x20d85c ≤ p.toNat ∧ p.toNat < 0x4292e8

theorem Metadata.input (h : Metadata p) : Inputs p :=
  SlotModel.Workspace.input (.inl ⟨by have := h.1; omega,by have := h.2; omega⟩)

theorem Metadata.outside (h : Metadata p) : SlotModel.SysTransition.OutsideCall 1 p := by
  unfold SlotModel.SysTransition.OutsideCall Schedule.OutsideTF Window
  rw [Schedule.procTF_nat]
  have index : (1 : Fin 16).val = 1 := rfl
  rw [index]
  unfold Metadata at h
  omega

theorem Metadata.scratch (h : Metadata p) : ¬ FamilyFiles.Scratch p := by
  unfold Metadata at h
  unfold FamilyFiles.Scratch Window
  omega

structure Facts (m : Ram) : Prop where
  names : Installer.Root m
  uid : callerUid 1 m = 2
  rootMode : inoMode m 0 = 0x41ed
  rootUid : inoUid m 0 = 0
  workMode : inoMode m 3 = 0x41ed
  workUid : inoUid m 3 = 2
  free : inoId m 4 = 0
  next : memLoad m 0x4292e0 64 = 5

theorem factsAtIssue (ready : SetupReady x) (tables : FsRun.RuntimeTables w x.cpu.external) :
    Facts x.cpu.external := by
  have key := tables.boot.key
  have work := tables.dir
  refine ⟨⟨key.dir_name,key.key_parent,work.id,work.nlink,work.parent,ready.initial.workName⟩,
    ?_,key.root_mode,key.root_uid,?_,work.uid,ready.initial.free 4 (by decide) (by decide),
    ready.initial.next⟩
  · have uid := ProcessRun.field_load x 1 (off := 700) (by decide)
    exact uid.trans (congrArg UInt32.toBitVec ready.uid)
  · change memLoad x.cpu.external 0x228c28 32 = 0x41ed
    apply memLoad_eq_of_memByte (by decide)
    intro i hi
    rw [← storedByte_memLoad _ _ (n := 64) i (by omega),ready.initial.workModeUid]
    exact (show ∀ j : Fin 4, storedByte 0x2000041ed#64 j.val = storedByte 0x41ed#32 j.val
      from by decide +kernel) ⟨i,hi⟩

theorem Facts.frame (h : Facts m) (fr : Frame Metadata m n) : Facts n := by
  have load (a : Addr) (width : Nat) (lo : 0x20d85c ≤ a.toNat)
      (hi : a.toNat + width/8 ≤ 0x4292e8) :
      memLoad n a width = memLoad m a width :=
    fr.load ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (load (nameField 1) 56 (by decide) (by decide)).trans h.names.secret
  · exact (load (inodeAddr 2 + 24) 32 (by decide) (by decide)).trans h.names.keyParent
  · exact (load (inodeAddr 3) 64 (by decide) (by decide)).trans h.names.workId
  · exact (load (inodeAddr 3 + 28) 32 (by decide) (by decide)).trans h.names.workLinks
  · exact (load (inodeAddr 3 + 24) 32 (by decide) (by decide)).trans h.names.workParent
  · exact (load (nameField 3) 40 (by decide) (by decide)).trans h.names.workName
  · exact (load (ProcessRun.fieldAddr 1 700) 32 (by decide) (by decide)).trans h.uid
  · exact (load (inodeAddr 0 + 16) 32 (by decide) (by decide)).trans h.rootMode
  · exact (load (inodeAddr 0 + 20) 32 (by decide) (by decide)).trans h.rootUid
  · exact (load (inodeAddr 3 + 16) 32 (by decide) (by decide)).trans h.workMode
  · exact (load (inodeAddr 3 + 20) 32 (by decide) (by decide)).trans h.workUid
  · exact (load (inodeAddr 4) 64 (by decide) (by decide)).trans h.free
  · exact (load 0x4292e0 64 (by decide) (by decide)).trans h.next

theorem Facts.root (h : Facts m) : Installer.Searchable m 0 := by
  refine ⟨by decide,?_,?_⟩
  · change inoMode m 0 &&& 0xf000 = 0x4000
    rw [h.rootMode]
    decide
  · change curSearch m 0 (callerUid 1 m)
    unfold curSearch searchBits
    rw [h.uid,h.rootUid,h.rootMode]
    decide

theorem Facts.work (h : Facts m) : Installer.Searchable m 3 := by
  refine ⟨by decide,?_,?_⟩
  · change inoMode m 3 &&& 0xf000 = 0x4000
    rw [h.workMode]
    decide
  · change curSearch m 3 (callerUid 1 m)
    unfold curSearch searchBits
    rw [h.uid,h.workUid,h.workMode]
    decide

end Kernel.Proofs.Direct.ProcessSetup
