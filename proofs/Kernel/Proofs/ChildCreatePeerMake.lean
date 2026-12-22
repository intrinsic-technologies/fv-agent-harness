import Kernel.Proofs.ChildCreatePeerOpen
import Kernel.Proofs.ChildAllocPlan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 580000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView (link)
open SlotModel.FsRecovery.Close (read_dword)
open SlotModel.FsRun.Pipe2 (Made cell_nat cell_eq)
open FsRun (number Balanced slot_read active_refs)
open ChildAlloc (Used FullRow)
variable {m n : Ram} {p i q : Fin 16} {f : Fin 32} {wr : Bool} {x y : PlatformState}

private theorem installedIndex {k o : Fin 128}
    (cell : memLoad m (Transport.fdAddr link p f) 16 = BitVec.ofNat 16 (k.val+1))
    (idx : number m p f = o.val + 1) : o = k := by
  have h := cell_nat m p f (v := k.val+1) (by omega) cell
  exact Fin.ext (Nat.succ.inj (idx.symm.trans h))

private theorem makeCell (bal : Balanced m) (live : Used m q) (change : Made p m n) :
    Cell n i f q wr ↔ Cell m i f q wr := by
  obtain ⟨r,d,e,k,h,tab,ends,_,_,_,free,r0,r1,f0,f1⟩ := change.out
  have distinct : q ≠ r := by
    intro eq
    subst r
    have used := read_dword m (Transport.pipeAddr FsRun.lm q.val) (by
      rw [FsRun.pipe_nat q.isLt]
      omega)
    rw [free] at used
    exact absurd (used.trans (congrArg UInt32.toNat live)) (by decide)
  rw [cellDescription,cellDescription]
  constructor
  · rintro ⟨j,idx,kind,obj⟩
    have left : j ≠ k := by
      rintro rfl
      exact distinct (Fin.ext (obj.symm.trans ends.row1.2.2))
    have right : j ≠ h := by
      rintro rfl
      exact distinct (Fin.ext (obj.symm.trans ends.row2.2.2))
    have other : ¬ (i = p ∧ (f = d ∨ f = e)) := by
      rintro ⟨hi,hf⟩
      subst i
      rcases hf with hf | hf
      · subst f
        exact left (installedIndex tab.cell0 idx)
      subst f
      exact right (installedIndex tab.cell1 idx)
    have low := cell_eq (tab.cells i f other)
    rw [ends.rows j left right] at kind obj
    exact ⟨j,(congrArg UInt16.toNat low).trans idx,kind,obj⟩
  rintro ⟨j,idx,kind,obj⟩
  have used := active_refs bal (i := i) (fd := f) (j := j) (by rw [slot_read]; exact idx)
  have left : j ≠ k := by rintro rfl; exact used r0
  have right : j ≠ h := by rintro rfl; exact used r1
  have other : ¬ (i = p ∧ (f = d ∨ f = e)) := by
    rintro ⟨hi,hf⟩
    subst i
    rcases hf with hf | hf
    · subst f
      exact Nat.succ_ne_zero _ (idx.symm.trans (cell_nat m p d (v := 0) (by decide) f0))
    subst f
    exact Nat.succ_ne_zero _ (idx.symm.trans (cell_nat m p e (v := 0) (by decide) f1))
  have low := cell_eq (tab.cells i f other)
  refine ⟨j,(congrArg UInt16.toNat low.symm).trans idx,?_⟩
  rw [ends.rows j left right]
  exact ⟨kind,obj⟩

theorem Exclusive.allocated (old : Exclusive x q) : Used x.cpu.external q :=
  ChildAlloc.used_of_word (s := fun _ => x) (p := q) (l := 0) old.live

private theorem fullHeader (fr : Frame (FullRow q) m n) (off : Nat) (ho : off ≤ 16) :
    field n q off = field m q off := by
  have area : Inside (FullRow q) (Transport.pipeAddr link q.val) 4120 := by
    have base : (Transport.pipeAddr link q.val).toNat = 0x212960 + 4120*q.val :=
      FsRun.pipe_nat q.isLt
    unfold Inside FullRow Window
    exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩
  exact congrArg UInt32.toNat (LoaderSpan.word32 fr _ (area.sub off 4 (by omega)).byte)

theorem Exclusive.pipeBody (old : Exclusive x q)
    (before : Balanced x.cpu.external) (after : Balanced y.cpu.external)
    (change : FsRun.SameChannels x.cpu.external y.cpu.external ∨
      Made p x.cpu.external y.cpu.external)
    (fr : Frame (FullRow q) x.cpu.external y.cpu.external) : Exclusive y q := by
  have hdr := fullHeader fr
  rcases change with same | made
  · exact ⟨(hdr 0 (by decide)).trans old.live,(hdr 12 (by decide)).trans old.head,
      (hdr 16 (by decide)).trans old.count,(binding_iff same 1 2 q false).mpr old.reader,
      (binding_iff same 1 3 q true).mpr old.writer,
      fun i fd wr b => old.only i fd wr ((binding_iff same i fd q wr).mp b)⟩
  exact old.byCells before after hdr fun _ _ _ => makeCell before old.allocated made

end Kernel.Proofs.Direct.ChildCreate
