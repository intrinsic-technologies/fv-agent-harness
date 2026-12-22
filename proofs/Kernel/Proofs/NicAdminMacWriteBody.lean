import Kernel.Proofs.NicAdminMacWriteFinish
import Kernel.Proofs.DwordCompareWriteChange
import Kernel.Proofs.DwordCompareWritePhysical

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep NonRow park_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev TameW (w : InitialWorld) (C : Prop) :=
  HighCert.ATrackTP w C ParkKeep (fun _ => False) (HighCopy.PoolLog w)

def FileCallsTameP (w : InitialWorld) (C : Prop) (x : View) (i : Fin 16) (s ret : Addr) : Prop :=
  ∀ k, Regular x i k → ∃ n v, ∀ y, FileEntry x i s ret k y →
    TameW w C n y (ColdGuardWrite.Exit w y (s-64) (fileIndex x k) v)

def RawPost (w : InitialWorld) (x : View) (i : Fin 16) (s ret : Addr) (z : View) : Prop :=
  LowReturn x i s ret z ∨ ∃ k v, Written w x i s ret k v z

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {s ret : Addr} {x : View}
  {d : Fin 32} {k : Fin 128}

theorem chooseFileP (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (inv : RuntimeTables w x.ram) (fd : x.regs[6] = bump d.val)
    (slot : slotNumber x.ram i d = k.val+1) (file : ofKind x.ram k.val = 1) :
    (∃ c, TameW w C c x (LowReturn x i s ret)) ∨
    ∃ k : Fin 128, Regular x i k ∧ ∃ c, TameW w C c x (FileEntry x i s ret k) := by
  by_cases deny : accessBits x.ram k = 0
  · exact .inl (lowStopP (.inl rfl)
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.readOnly h.call fd slot file deny))
  obtain ⟨bound,key,dir⟩ := activeFile inv.files inv.balanced slot file
  rcases stageP (C := C) hw Ci h
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.prepareFile h.call fd slot file deny)
      with ⟨bad,m,run⟩ | ⟨ok,m,run⟩
  · exact .inl ⟨m,run.weaken fun _ q => .fail bad q⟩
  exact .inr ⟨k,⟨⟨d,fd,slot⟩,file,deny,bound,key,dir,ok⟩,m+(seekCost x.ram k + 5),
    run.bind fun _ r => r.callFileP h bound⟩

abbrev ReducedWrite (w : InitialWorld) (C : Prop) :=
  HighCert.ATrackTP w C (NonRow ParkKeep) (fun _ => False) (HighCopy.PoolLog w)

theorem chooseP (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (inv : RuntimeTables w x.ram) :
    (∃ c, ReducedWrite w C c x (LowReturn x i s ret)) ∨
    ∃ k : Fin 128, Regular x i k ∧ ∃ c, TameW w C c x (FileEntry x i s ret k) := by
  by_cases high : 32 ≤ x.regs[6].toNat
  · exact .inl <| lowReducedP (lowStopP (.inl rfl)
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.aboveLimit h.call high))
  let d : Fin 32 := ⟨x.regs[6].toNat,by omega⟩
  have fd : x.regs[6] = bump d.val := by simp [bump,d]
  by_cases ok : 0 < slotNumber x.ram i d ∧ slotNumber x.ram i d ≤ 128
  · let k : Fin 128 := ⟨slotNumber x.ram i d - 1,by omega⟩
    have slot : slotNumber x.ram i d = k.val+1 := (Nat.sub_add_cancel ok.1).symm
    by_cases file : ofKind x.ram k.val = 1
    · exact (chooseFileP hw Ci h inv fd slot file).imp lowReducedP id
    by_cases pipe : ofKind x.ram k.val = 4
    · obtain ⟨p,obj,fit⟩ := activePipe inv.files inv.balanced inv.ends slot pipe
      have path : PipePath i (s+80) ret x p := ⟨h.call,⟨d,k,fd,slot,pipe,obj⟩,fit⟩
      exact .inl (path.runP hw Ci h)
    exact .inl <| lowReducedP (lowStopP (.inl rfl)
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.wrongKind h.call fd slot file pipe))
  exact .inl <| lowReducedP (lowStopP (.inl rfl)
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.invalidSlot h.call fd ok))

theorem sys_writeTameP (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x)
    (calls : FileCallsTameP w C x i s ret) :
    ∃ n, ReducedWrite w C n x (RawPost w x i s ret) := by
  rcases chooseP (C := C) hw Ci src.toInput src.tables with ⟨n,low⟩ | ⟨k,reg,n,run⟩
  · exact ⟨n,low.weaken fun _ q => .inl q⟩
  obtain ⟨m,v,call⟩ := calls k reg
  have raw : TameW w C (n+(m+(checkCost v+4))) x (RawPost w x i s ret) :=
    run.bind fun y e => (call y e).bind fun _ q =>
    (e.finishExitP src reg q).weaken fun _ q => .inr ⟨k,v,q⟩
  exact ⟨_,raw.mono fun _ hp => hp.1⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
