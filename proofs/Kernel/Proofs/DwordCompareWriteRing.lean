import Kernel.Proofs.DwordCompareWriteStage
import Kernel.Proofs.PrepCopyPipeBounds

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.FsRun.Create (delta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i p : Fin 16} {s ret ptr : Addr} {x y z : View}
  {path : Bool} {n : Nat}

theorem Staged.meta (r : Staged x i s ret ptr path y) (area : CopyArea s) :
    Frame belowBuffer x.ram y.ram :=
  r.frame.mono fun _ => area.meta x

theorem Staged.header (r : Staged x i s ret ptr path y) (area : CopyArea s) (p : Fin 16) :
    Pipe.head y.ram p = Pipe.head x.ram p ∧ Pipe.count y.ram p = Pipe.count x.ram p := by
  have fr := r.meta area
  refine ⟨?_,by rw [← pipeCountEq,← pipeCountEq,pipeCountFrame fr]⟩
  apply fr.load
  unfold Inside belowBuffer
  rw [Pipe.head_nat]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem Staged.afterPipe (r : Staged x i s ret ptr path y) (area : Area (s+80) 32)
    (q : Pipe.WritePost p n y z) : Carried x (s+80) ret z := by
  refine ⟨(q.regs 4 (by decide) (by decide)).trans r.held.sp,?_,
    (q.regs 12 (by decide) (by decide)).trans r.held.r12,
    (q.regs 13 (by decide) (by decide)).trans r.held.r13,
    (q.regs 15 (by decide) (by decide)).trans r.held.r15,
    fun a ha => q.present a (r.held.present a ha)⟩
  apply r.held.saved.frame area
  apply q.frame.mono
  intro a ha
  have := area.lo
  unfold Pipe.outsideWrite
  unfold Window at *
  rw [Pipe.data_nat,Pipe.count_nat]
  omega

def RingBytes (x : View) (i p : Fin 16) (m : Ram) : Prop :=
  ∀ j, j < count x.regs[1] → ∃ a, userByteAddress x.ram i (x.regs[2].toNat+j) true a ∧
    peek m (Pipe.ring p (Pipe.head x.ram p + Pipe.count x.ram p) j) = peek x.ram a

theorem Staged.written (r : Staged x i s ret ptr path y) (h : Input i s ret x)
    (q : Pipe.WritePost p (count x.regs[1]) y z) : RingBytes x i p z.ram := by
  obtain ⟨head,num⟩ := r.header h.area p
  intro j hj
  obtain ⟨a,hit,read⟩ := r.bytes j hj
  refine ⟨a,hit,?_⟩
  change peek y.ram (Pipe.buf + bump j) = peek x.ram a at read
  have present := h.backing a (userByteAddress_in_slot hit)
  rw [← head,← num,q.copied j hj,read]
  cases ha : peek x.ram a with
  | none => rw [ha] at present; contradiction
  | some b => rfl

structure PipeDone (x : View) (i p : Fin 16) (s ret : Addr) (z : View) : Prop where
  out : ABI x (s+80) ret (size x) z
  frame : Frame (fun q => buffered x s q ∧ Pipe.outsideWrite p q) x.ram z.ram
  fixed : Frame (Window (Pipe.base p).toNat 16) x.ram z.ram
  head : Pipe.head z.ram p = Pipe.head x.ram p
  progress : (Pipe.count z.ram p).toNat = (Pipe.count x.ram p).toNat + count x.regs[1]
  bound : (Pipe.count z.ram p).toNat ≤ 4096
  copied : RingBytes x i p z.ram

theorem pipeFixed (area : CopyArea s)
    (fr : Frame (fun q => buffered x s q ∧ Pipe.outsideWrite p q) x.ram z.ram) :
    Frame (Window (Pipe.base p).toNat 16) x.ram z.ram := by
  apply fr.mono
  intro a ha
  have base : (Pipe.base p).toNat = 0x212960 + 0x1018*p.val := Direct.FsRun.pipe_nat p.isLt
  unfold Window at ha
  refine ⟨area.meta x (by unfold belowBuffer; omega),?_⟩
  unfold Pipe.outsideWrite Window
  rw [Pipe.data_nat,Pipe.count_nat]
  omega

theorem Staged.pipeReturn (r : Staged x i s ret ptr true y) (h : Input i s ret x)
    (room : fits x p) (q : Pipe.WritePost p (count x.regs[1]) y z) :
    Cert 4 z (PipeDone x i p s ret) := by
  obtain ⟨head,num⟩ := r.header h.area p
  unfold fits at room
  rw [pipeCountEq] at room
  have progress := q.progress (by rw [num]; exact room)
  rw [num] at progress
  have fr : Frame (fun a => buffered x s a ∧ Pipe.outsideWrite p a) x.ram z.ram :=
    (r.frame.mono fun _ ha => ha.1).trans (q.frame.mono fun _ ha => ha.2)
  refine ((r.afterPipe h.call.area q).finish h.call q.pc q.ax).weaken ?_
  rintro u ⟨out,eq⟩
  refine ⟨out,?_,?_,?_,?_,?_,?_⟩ <;> rw [eq]
  · exact fr
  · exact pipeFixed h.area fr
  · exact q.head_eq.trans head
  · exact progress
  · rw [progress]; exact room
  exact r.written h q

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
