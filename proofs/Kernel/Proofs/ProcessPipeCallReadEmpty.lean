import Kernel.Proofs.ProcessPipeCallReadExit
import Kernel.Proofs.ProcessPipeCallAttempt
import Kernel.Proofs.ProcessRingsLocal

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {b c : PlatformState}
  {s : TraceStates} {k j u r l t : Nat} {p : Rings.Pipe} {i q : Fin 16}
  {sp ret : Addr} {x : View} {J : Addr → UInt8 → Prop} {n : Nat}

theorem readFullOrEmpty (x : View) (i q : Fin 16) :
    readSize x i q = 0 ∨ x.regs[1] ≠ 0 ∧ SysRead.available x.ram q ≠ 0 ∧
      SysRead.permitted x i (SysRead.amount x q) = 0 := by
  by_cases ok : SysRead.permitted x i (SysRead.amount x q) = 0
  · by_cases zero : x.regs[1] = 0
    · left; simp [readSize,SysRead.amount,SysRead.count,zero]
    by_cases empty : SysRead.available x.ram q = 0
    · left; simp [readSize,SysRead.amount,empty]
    exact .inr ⟨zero,empty,ok⟩
  exact .inl (ite_eq_right ok)

variable [Kernel.Proofs.NetworkConfig]

theorem emptyCount (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (empty : n = 0)
    (path : Span e sig (ReadCheck C (ReadRangeKeep n) J w e sig) u (traceWith e sig b u) r c)
    (lo : u ≤ t) (hi : t < r) :
    Rings.count (traceWith e sig b) (t+1) p = Rings.count (traceWith e sig b) t p := by
  have edge := (publicAttempt sim cov path).2.2 t lo hi
  have fr := trap_keep edge.1.1.1 hw (fun _ _ mem hp =>
    edge.1.2.1.1.1 _ _ mem ⟨hp.phys,fun pos => by omega⟩)
  exact (quiet_of_rows (s := traceWith e sig b) (t := t) (p := p)
    (fr.mono fun _ hp => BootRows.park hp)).cnt

theorem emptyReadExit (hw : valid w) (before : j < u) (after : u < l)
    (args : Arguments s j (view (s u))) (tree : UserState.Tree (s j).cpu.external i)
    (pre : Frame (UserState.Reads i) (s j).cpu.external (s u).cpu.external)
    (st : SysRead.Stack sp)
    (res : HighCert.TrapResult (fun _ => False) w e (s u) (fun y =>
      SysRead.Post i sp ret (view (s u)) y ∧ Response i (row p) sp ret (view (s u)) y ∧
      Bounded (s u).cpu.GPR[1] y.regs[0]) c)
    (post : Frame (UserState.Reads i) c.cpu.external (s l).cpu.external)
    (retained : (s l).cpu.GPR[0] = c.cpu.GPR[0])
    (empty : readSize (view (s u)) i (row p) = 0) :
    ((s l).cpu.GPR[0] = kBlock ∨ NoTransfer s i j l p false) ∧ Unchanged i (s j) (s l) := by
  obtain ⟨_,_,_,_,_,_,y,⟨_,response,_⟩,mt,stable⟩ := res
  have ax : (s l).cpu.GPR[0] = y.regs[0] := by
    rw [retained]
    change (view c).regs[0] = _
    rw [mt.regs]
  rcases readAttempt response.effect before after rfl args.len args.ptr tree (usedPages pre)
    with ⟨gt,piped⟩ | ⟨stop,other⟩
  · have eq := (response.copied gt piped).1
    omega
  refine ⟨other.imp (fun h => ax.trans h) (fun h => h ax),
    unchangedOfReads tree (pre.trans (Frame.trans ?_
      ((UserImage.reads_frame hw stable i).trans post)))⟩
  refine stop.frame.mono fun a ha => ?_
  have := ha.bounds
  have lo := st.lo
  have hi := st.hi
  unfold SysRead.stable Window
  omega

end Kernel.Proofs.Direct.ProcessPipeCall
