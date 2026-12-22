import Kernel.Proofs.ProcessPipeCallKeep
import Kernel.Proofs.ProcessPipeCallWriteFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {b : PlatformState}
  {k u r t : Nat} {p q : Rings.Pipe} {i : Slot} {sp ret : Addr} {x : View}
  {v : Bool} {xs : List UInt8} {a c : PlatformState}
local notation "run" => traceWith e sig b

theorem writeSelectedOfCommit (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u) (sel : selected x.ram i x.regs[6] p true)
    (path : Span e sig (WriteVisit C w e sig x i sp ret) u (run u) r c)
    (lo : u ≤ t) (hi : t < r) (hit : Commit run k t q v xs) : q = p := by
  have step := WriteVisit.progress hw sim cov path lo hi (commitChanged hit)
  obtain ⟨d,o,fd,slot,_,obj⟩ := step.1.live
  obtain ⟨d',o',fd',slot',_,obj'⟩ := sel
  have eq := congrArg BitVec.toNat (fd.symm.trans fd')
  rw [bump,bump,addr_nat (by omega : d.val < 2^64),addr_nat (by omega : d'.val < 2^64)] at eq
  have dd : d = d' := Fin.ext eq
  subst d'
  have idx : o = o' := Fin.ext (Nat.add_right_cancel (slot.symm.trans slot'))
  subst o'
  exact Fin.ext (obj.symm.trans obj')

theorem readSelectedOfCommit (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u)
    (path : Span e sig (ReadPhase C (NonRow PhysKeep) w e sig b a i (row p) sp ret u x)
      u (run u) r c)
    (lo : u ≤ t) (hi : t < r) (hit : Commit run k t q v xs) : q = p := by
  have change := commitChanged hit
  rcases (publicAttempt sim cov path).2.2 t lo hi with full | ⟨_,_,_,_,_,_,_,_,_,_,fr⟩
  · have keep := trap_keep full.1.1.1 hw (fun _ _ mem hp => full.1.2.1.1.1 _ _ mem hp.phys)
    have qt := quiet_of_rows (s := run) (t := t) (p := q)
      (keep.mono fun _ hp => BootRows.park hp)
    exact (change qt.cnt).elim
  by_cases ne : q = p
  · exact ne
  exfalso
  apply change
  apply countOutside (s := run) (t := t) (q := q) (a := Pipe.headAddr (row p)) (n := 8) (fr.mono fun _ hp => .inr hp)
  have hd := Pipe.head_nat (row p)
  have cnt := Pipe.count_nat (row q)
  have neq : (row q).val ≠ (row p).val := fun eq => ne (Fin.ext eq)
  omega

end Kernel.Proofs.Direct.ProcessPipeCall
