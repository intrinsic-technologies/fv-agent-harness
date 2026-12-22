import Kernel.Proofs.FlowCertAssemblyUserPauses
import Kernel.Proofs.UserRunFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

theorem initInstruction (hb : Booted pin w e b)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (tr : UserRun.Transition w e sig b k x i y o) :
    RunService.Unused e sig b (k+1) y ∨ ∃ h, RunService.Marked e sig b h (k+1) y := by
  obtain ⟨t,ret,eq⟩ := tr.retirement
  rw [show y = (complete e (raiseSignal (sig k) x) t).1 from congrArg Prod.fst eq]
  rcases init with unused | ⟨h,online⟩
  · exact .inl (unused.user hb ret)
  · exact .inr ⟨h,online.retire hb ret⟩

theorem User.request {m j n : Nat} {ip : Addr}
    (src : User w e sig b k x i) (p : Here w e sig b k x)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (before : RunNmi.UserPauses i w e sig k x m (traceWith e sig b m))
    (load : UserRun.Transition w e sig b m (traceWith e sig b m) i
      (traceWith e sig b (m+1)) (obsWith e sig b m))
    (cpu : UserRun.AtUser w sig (m+1) i (traceWith e sig b (m+1)))
    (number : regRax (traceWith e sig b (m+1)).cpu = 31)
    (pauses : RunNmi.UserPauses i w e sig (m+1) (traceWith e sig b (m+1)) j (traceWith e sig b j))
    (history : Span e sig (UserRun.UserEdge w e sig b i) k x (j+1) (traceWith e sig b (j+1)))
    (issued : SlotModel.SysTransition.IssuedCall w e sig b j i n ip) :
    regRax (traceWith e sig b j).cpu = 31 ∧
    User w e sig b j (traceWith e sig b j) i ∧
    Stop w e sig b (j+1) (traceWith e sig b (j+1)) ∧
    Here w e sig b (j+1) (traceWith e sig b (j+1)) ∧
    Span e sig (fun l u _ _ => Here w e sig b l u ∧ Stop w e sig b l u ∧ Advance w e sig b l u)
      k x (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨atLoad,first,armed,early⟩ := src.pauseSpan p init before
  have lo := early.fold (fun a _ => k ≤ a) (Nat.le_refl k)
    fun _ _ _ _ h _ _ => Nat.le.step h
  have le := pauses.replay.fold (fun a _ => m+1 ≤ a) (Nat.le_refl (m+1))
    fun _ _ _ _ h _ _ => Nat.le.step h
  have checks := (history.traced p.atIndex p.covered).2.2
  have logged := checks m lo (by omega)
  obtain ⟨moved,next,afterLoad⟩ :=
    atLoad.onInstruction first load logged cpu (userDevice p.boot armed load)
  obtain ⟨caller,atCall,_,later⟩ := next.pauseSpan afterLoad (initInstruction p.boot armed load) pauses
  have out := Stop.syscall caller rfl issued
  have event := checks j (by omega) (Nat.lt_succ_self _)
  have entry := (history.map (Q := Edge e sig) fun _ _ _ _ edge _ => edge).traced p.atIndex p.covered
  have edge := entry.2.2 j (by omega) (Nat.lt_succ_self _)
  have done := hereNext atCall edge event.run event.control out
  have advanced : Advance w e sig b j (traceWith e sig b j) :=
    ⟨event.replay,.inr ⟨_,_,edge,event.run,event.control,.stop out⟩⟩
  refine ⟨?_,caller,out,done,?_⟩
  · unfold regRax at number ⊢
    rw [pauses.gpr,number]
  · exact ((early.snoc load.edge ⟨first,.user atLoad,moved⟩).trans later).snoc edge
      ⟨atCall,.user caller,advanced⟩

end Kernel.Proofs.Direct.Assembly
