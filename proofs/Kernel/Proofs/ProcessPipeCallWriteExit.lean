import Kernel.Proofs.ProcessPipeCallWriteTrap
import Kernel.Proofs.ProcessPipeCallReadExit
import Kernel.Proofs.ProcessPipeCallSlotFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {c : PlatformState}
  {j t l : Nat} {sp ret : Addr} {s : TraceStates} {p : Rings.Pipe}

theorem writeExit (hw : valid w) (before : j < t) (after : t < l)
    (args : Arguments s j (view (s t))) (tree : UserState.Tree (s j).cpu.external i)
    (pre : Frame (UserState.Reads i) (s j).cpu.external (s t).cpu.external)
    (src : Source w i sp ret (view (s t)))
    (res : HighCert.TrapResult (fun _ => False) w e (s t) (fun y =>
      LowReturn (view (s t)) i sp ret y ∧ WriteResponse (view (s t)) i (row p) sp ret y) c)
    (post : Frame (UserState.Reads i) c.cpu.external (s l).cpu.external)
    (retained : (s l).cpu.GPR[0] = c.cpu.GPR[0]) :
    let x := view (s t)
    Unchanged i (s j) (s l) ∧ Bounded (s j).cpu.GPR[2] (s l).cpu.GPR[0] ∧
      ((s l).cpu.GPR[0] = kBlock ∨ NoTransfer s i j l p true ∨
        0 < count x.regs[1] ∧ Sent w x i (row p) sp ret (view c)) := by
  obtain ⟨_,_,_,_,_,back,y,⟨low,response⟩,mt,stable⟩ := res
  have resultEq : (s l).cpu.GPR[0] = y.regs[0] := by
    rw [retained]
    change (view c).regs[0] = _
    rw [mt.regs]
  have written := (writeReads src (.inl low) i).trans (UserImage.reads_frame hw stable i)
  refine ⟨unchangedOfReads tree ((pre.trans written).trans post),?_,?_⟩
  · rw [← args.len,resultEq]
    exact lowBounded low
  cases response with
  | broken no ax =>
    exact .inr (.inl (.inr (.inr ⟨rfl,resultEq.trans ax,t,before,after,readersZero no⟩)))
  | zero empty ax =>
    refine .inr (.inl (.inl ⟨resultEq.trans ax,.inl ?_⟩))
    rw [← args.len,empty]
    rfl
  | blocked _ ax => exact .inl (resultEq.trans ax)
  | denied bad ax =>
    refine .inr (.inl (.inr (.inl ⟨resultEq.trans ax,t,before,after,?_⟩)))
    have denied := inaccessible tree (usedPages pre) (countBound (view (s t)).regs[1])
      (va := (view (s t)).regs[2]) (wr := false) bad
    rw [args.ptr,count,args.len] at denied
    exact denied
  | pushed pos done => exact .inr (.inr ⟨pos,done.sent mt stable back⟩)

end Kernel.Proofs.Direct.ProcessPipeCall
