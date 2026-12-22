import Kernel.Proofs.ChildCreatePeersSpec
import Kernel.Proofs.ChildCreateHeader
import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.ChildCreateApproachSpec
import Kernel.Proofs.FsRecoverySysCloseRetains

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView (link)
variable {x y z : PlatformState} {q : Fin 16}

theorem Allocation.exclusive (h : Allocation x y q) : Exclusive y q :=
  ⟨h.live,h.head,h.count,h.reader,h.writer,h.only⟩

theorem PreservedTables.trans (a : PreservedTables x y) (b : PreservedTables y z) :
    PreservedTables x z :=
  ⟨fun h => b.1 (a.1 h),fun r h => b.2 r (a.2 r h)⟩

private theorem low {m n : Ram} (h : FsRun.SameChannels m n) (p : Fin 16) (f : Fin 32) :
    ramReadU16 n (Transport.fdAddr link p f) = ramReadU16 m (Transport.fdAddr link p f) := by
  rw [FsRun.fd_low,← h.fd,← FsRun.fd_low]

theorem binding_iff (h : FsRun.SameChannels x.cpu.external y.cpu.external)
    (p : Fin 16) (fd : Nat) (r : Fin 16) (wr : Bool) :
    Binding y p fd r wr ↔ Binding x p fd r wr := by
  unfold Binding ProcessView.descriptor
  apply exists_congr
  intro f
  apply exists_congr
  intro o
  rw [low h p f,← h.refs o,← h.kind o,← h.obj o]

theorem PreservedTables.files (fr : Frame Registry.fileBytes x.cpu.external y.cpu.external) :
    PreservedTables x y := by
  have same := FsRun.SameChannels.of_files fr
  constructor
  · intro avail
    dsimp only [Available]
    rw [low same 1 0,low same 1 1,low same 1 2,low same 1 3]
    exact avail
  · intro r ex
    have eq := (FsRun.file_headers fr).2 r
    refine ⟨?_,?_,?_,(binding_iff same 1 2 r false).mpr ex.reader,
      (binding_iff same 1 3 r true).mpr ex.writer,fun p fd wr h =>
        ex.only p fd wr ((binding_iff same p fd r wr).mp h)⟩
    · rw [field_used,eq,← field_used]
      exact ex.live
    · rw [field_head,eq,← field_head]
      exact ex.head
    · rw [field_count,eq,← field_count]
      exact ex.count

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open FsRun (RuntimeTables Balanced SameChannels fileKind object number)
open SlotModel.FsRecovery.Close (Retains)
variable {x y z : PlatformState} {p : Fin 16} {w : InitialWorld}

theorem SlotFrame.refl (x : PlatformState) (p : Fin 16) : SlotFrame x x p :=
  ⟨fun _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ => Iff.rfl⟩

theorem SlotFrame.trans (a : SlotFrame x y p) (b : SlotFrame y z p) : SlotFrame x z p := by
  refine ⟨fun f => (b.index f).trans (a.index f),?_,
    fun fd row wr => (b.binding fd row wr).trans (a.binding fd row wr)⟩
  intro f o slot
  have first := a.fields f o slot
  have second := b.fields f o ((a.index f).trans slot)
  exact ⟨second.1.trans first.1,second.2.trans first.2⟩

theorem SlotFrame.same (s : SameChannels x.cpu.external y.cpu.external) (p : Fin 16) :
    SlotFrame x y p := by
  refine ⟨?_,?_,binding_iff s p⟩
  · intro f
    unfold number
    rw [FsRun.fd_low,FsRun.fd_low,← s.fd]
  intro _ o _
  unfold fileKind object
  rw [Nat.add_sub_cancel,← s.kind o,← s.obj o]
  exact ⟨rfl,rfl⟩

theorem SlotFrame.files (fr : Frame Registry.fileBytes x.cpu.external y.cpu.external)
    (p : Fin 16) : SlotFrame x y p := SlotFrame.same (.of_files fr) p

theorem SlotFrame.release (before : Balanced x.cpu.external)
    (after : RuntimeTables w y.cpu.external) (fr : Retains x.cpu.external y.cpu.external)
    (same : ∀ f, number y.cpu.external p f = number x.cpu.external p f) : SlotFrame x y p := by
  have fields (f : Fin 32) (o : Fin 128) (slot : number x.cpu.external p f = o.val + 1) :
      fileKind y.cpu.external (o.val + 1) = fileKind x.cpu.external (o.val + 1) ∧
      object y.cpu.external (o.val + 1) = object x.cpu.external (o.val + 1) := by
    have idx := (same f).trans slot
    have saved := fr.description after (q := p) (f := f)
      (by rw [idx]; exact Nat.succ_ne_zero _)
    rw [idx] at saved
    exact ⟨saved.1.symm,saved.2.symm⟩
  refine ⟨same,fields,?_⟩
  intro fd row write
  constructor
  · intro h
    obtain ⟨f,rfl,o,num,kind,obj⟩ := h.cell
    have idx := (same f).symm.trans num
    have saved := fields f o idx
    exact Cell.binding (f := f) before ⟨o,idx,saved.1.symm.trans kind,saved.2.symm.trans obj⟩
  intro h
  obtain ⟨f,rfl,o,num,kind,obj⟩ := h.cell
  have saved := fields f o num
  exact Cell.binding (f := f) after.balanced
    ⟨o,(same f).trans num,saved.1.trans kind,saved.2.trans obj⟩

end Kernel.Proofs.Direct.ChildCreate
