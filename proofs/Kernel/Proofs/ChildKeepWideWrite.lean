import Kernel.Proofs.NicAdminMacTrapXK
import Kernel.Proofs.ChildKeepWide
import Kernel.Proofs.UserCopyReplay

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.ChildKeepWideReplay [
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep => Kernel.Proofs.Direct.ChildKeep.Wide.PhysKeep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phys_kstack => Kernel.Proofs.Direct.ChildKeep.Wide.phys_kstack,
  Kernel.Proofs.Direct.SlotModel.SysTransition.phys_frame_away => Kernel.Proofs.Direct.ChildKeep.Wide.word_away,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.bounds => Kernel.Proofs.Direct.ChildKeep.Wide.PhysKeep.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_buf => Kernel.Proofs.Direct.ChildKeep.Wide.PhysKeep.not_buf,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_offset => Kernel.Proofs.Direct.ChildKeep.Wide.PhysKeep.not_offset,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_meta => Kernel.Proofs.Direct.ChildKeep.Wide.PhysKeep.not_meta,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep.not_pool => Kernel.Proofs.Direct.ChildKeep.Wide.PhysKeep.not_pool
] in
  Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.stageP
  Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.chooseFileP
  Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileEntry.finishExitP
  Kernel.Proofs.Direct.SlotModel.RamfsWrite.fileCallsTameX

namespace Kernel.Proofs.Direct.ChildKeep.Wide
open Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.Direct.SlotModel.DwordCompare.Write (checkCost)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.ChildKeepWideReplay.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open Kernel.Proofs.ChildKeepWideReplay.Kernel.Proofs.Direct.SlotModel.RamfsWrite (fileCallsTameX)

variable {w : InitialWorld} {i : Fin 16}

theorem stageFor {C : Prop} {s ptr ret : Addr} {x : View} {n : Nat} {path : Bool}
    (hw : valid w) (ci : C → i ≠ 0) (input : Write.Input i s ret x)
    (start : SlotModel.StackCopy.SCertX n x (Write.Ready x (s+80) ret ptr (Write.copySite path))) :
    (Write.result x i ≠ 0 ∧ ∃ cost, SlotModel.HighCert.ATrackX w C ParkKeep (fun _ => False)
      (SlotModel.HighCopy.PoolLog w) cost x (Write.Faulted x s ret)) ∨
    (Write.result x i = 0 ∧ ∃ cost, SlotModel.HighCert.ATrackX w C ParkKeep (fun _ => False)
      (SlotModel.HighCopy.PoolLog w) cost x (Write.Staged x i s ret ptr path)) := by
  rcases stageP (C := C) (path := path) hw ci input start with
    ⟨bad,cost,run⟩ | ⟨ok,cost,run⟩
  · exact .inl ⟨bad,cost,run.mono fun _ hp => hp.phys⟩
  exact .inr ⟨ok,cost,run.mono fun _ hp => hp.phys⟩

theorem fileTrackFor {C : Prop} {s ret : Addr} {x : View} {d : Fin 32} {k : Fin 128}
    (hw : valid w) (ci : C → i ≠ 0) (src : Write.Source w i s ret x) (fd : x.regs[6] = bump d.val)
    (slot : slotNumber x.ram i d = k.val+1) (file : ofKind x.ram k.val = 1) :
    ∃ n, SlotModel.HighCert.ATrackX w C ParkKeep (fun _ => False) (SlotModel.HighCopy.PoolLog w)
      n x (Write.RawPost w x i s ret) := by
  rcases chooseFileP (C := C) hw ci src.toInput src.tables fd slot file with
    ⟨n,low⟩ | ⟨r,reg,n,run⟩
  · exact ⟨n,(low.mono (K' := ParkKeep) fun _ hp => hp.phys).weaken fun _ q => .inl q⟩
  obtain ⟨m,v,call⟩ := fileCallsTameX hw C src r reg
  refine ⟨n+(m+(checkCost v+4)),?_⟩
  refine SlotModel.HighCert.ATrackX.mono (K := PhysKeep) ?_ (fun _ hp => hp.phys)
  exact run.bind fun y entry => (call y entry).bind fun _ q =>
    (FileEntry.finishExitP (C := C) (D := fun _ => False) (J := SlotModel.HighCopy.PoolLog w) entry src reg q).weaken fun _ out => .inr ⟨r,v,out⟩

end Kernel.Proofs.Direct.ChildKeep.Wide
