import Kernel.Proofs.ProcessPipeCallMeasuredFront
import Kernel.Proofs.ProcessPipeCallPrepared
import Kernel.Proofs.ProcessPipeCallObserved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition (ReadCursor ReadSaved)
open Kernel.Proofs.Direct.PrepCopy hiding Copied
open Kernel.Proofs.Direct.ProcessRings (Tick Inv)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x z : View} {j k d u n : Nat} {s : TraceStates} {o : StepObs}
  {b a start : PlatformState} {sp ret : Addr} {p : Rings.Pipe} {i : Fin 16}

theorem measuredCopy (st : SysRead.Stack sp)
    (rdy : Prepared i (row p) sp ret x z) (cur : ReadCursor w e sig b start u z a)
    (saved : Frame (ReadSaved (row p)) a.cpu.external (s (k+d)).cpu.external)
    (edge : Measured (row p) (SysRead.amount x (row p)) z.ram
      (k+d) (s (k+d)) (s (k+d+1)) o)
    (tree : UserState.Tree x.ram i)
    (len : x.regs[1] = (s j).cpu.GPR[2]) (va : x.regs[2] = (s j).cpu.GPR[6])
    (tick : Tick s k d p) (inv : Inv s k (d+1) p)
    (live : Rings.live s k p (d+1)) (change : Rings.count s (k+d+1) p ≠ Rings.count s (k+d) p) :
    let data := popped s k d p (SysRead.amount x (row p))
    Commit s k (k+d) p false data ∧ Copied s i j (k+d) p false data := by
  obtain ⟨cnt,hd,low⟩ := edge.front tick inv live change rdy.enough (SysRead.amount_le _ _)
  have fr : Frame FsRun.Records x.ram z.ram :=
    rdy.frame.mono fun _ hp => st.low i (by have := hp.2; omega)
  rw [countKeep fr] at cnt
  rw [headKeep fr] at hd
  have enough : SysRead.amount x (row p) ≤ Rings.count s (k+d) p := by
    rw [cnt]
    exact Nat.min_le_left _ _
  have pos : 0 < SysRead.amount x (row p) := by have := low.cnt; omega
  refine ⟨popCommit live pos ?_,?_⟩
  · rw [← Nat.add_assoc,low.cnt,Nat.sub_add_cancel enough]
  obtain ⟨bytes,tables,ring⟩ := consumeAtCut (p := p) (C := True)
    (K := fun _ => False) (J := fun _ _ => False) st rdy.frame cur (.zero _ _) rdy.bytes
  have reads : Frame (UserState.Reads i) a.cpu.external (s (k+d)).cpu.external :=
    saved.mono fun _ hp => .inl ⟨i,hp⟩
  simp only [Copied,Bool.false_eq_true,ite_false]
  refine ⟨?_,readAtMod (readFrame bytes (reads.mono fun _ hp => .inl hp)) hd
    (ring.trans (saved.mono ?_)) va tree (tables.trans (readsTables reads))⟩
  · rw [popped,List.length_ofFn,SysRead.amount,SysRead.count,len,cnt]
    exact Nat.min_comm _ _
  intro q hq
  have data := Pipe.data_nat (row p)
  have head := Pipe.head_nat (row p)
  right
  unfold Window at hq
  unfold FsRun.Records Window
  omega

end Kernel.Proofs.Direct.ProcessPipeCall
