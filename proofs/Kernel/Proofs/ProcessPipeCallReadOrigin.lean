import Kernel.Proofs.ProcessPipeCallMeasuredRead
import Kernel.Proofs.ProcessPipeCallOnce
import Kernel.Proofs.ProcessPipeCallResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {x : View} {b start a c : PlatformState} {s : TraceStates} {o : StepObs}
  {j k l d t u : Nat} {sp ret : Addr} {i : Fin 16} {p : Rings.Pipe}
  {wr : Bool} {xs : List UInt8}

theorem ReadInProgress.measured
    (h : ReadInProgress C K w e sig b start i (row p) sp ret u x t a c o)
    (st : SysRead.Stack sp) :
    Measured (row p) (SysRead.amount x (row p)) x.ram t a c o := by
  obtain ⟨_,_,z,_,_,_,rdy,_,_,mark,_⟩ := h
  have fr : Frame FsRun.Records x.ram z.ram :=
    rdy.frame.mono fun _ hp => st.low i (by have := hp.2; omega)
  intro r atA atC q eq
  have step := mark r atA atC q eq
  unfold PrepCopy.Pipe.newHead at step ⊢
  rw [countKeep fr,headKeep fr] at step
  exact step

theorem ReadInProgress.once (st : SysRead.Stack sp)
    (path : ∀ t, u ≤ t → t < l → Rings.count s (t+1) p ≠ Rings.count s t p →
      ∃ o, ReadInProgress C K w e sig b start i (row p) sp ret u x t (s t) (s (t+1)) o) :
    OneChange s p (SysRead.available x.ram (row p))
      (SysRead.available x.ram (row p) - SysRead.amount x (row p)) u l := by
  intro r lo hi ne
  obtain ⟨o,h⟩ := path r lo hi ne
  rcases h.measured st s rfl rfl p rfl with same | ⟨cnt,_,lower⟩
  · exact (ne same).elim
  exact ⟨cnt,by rw [lower.cnt,cnt]; try rfl⟩

theorem ReadInProgress.origin
    (h : ReadInProgress C K w e sig b start i (row p) sp ret u x
      (k+d) (s (k+d)) (s (k+d+1)) o)
    (st : SysRead.Stack sp) (args : Arguments s j x)
    (tree : UserState.Tree (s j).cpu.external i)
    (prior : Frame (UserState.Reads i) (s j).cpu.external x.ram)
    (tick : ProcessRings.Tick s k d p) (inv : ProcessRings.Inv s k (d+1) p)
    (step : Rings.Step s k d) (hit : Commit s k (k+d) p wr xs)
    (first : k ≤ j) (before : j < u)
    (call : Call pin s i j) (ep : Endpoint s i j p false) (number : nr s j = scalar false)
    (gap : Away s i j (k+d+1)) (id : pid s (k+d) i = pid s j i) :
    wr = false ∧ xs = Direct.ProcessPipeCall.popped s k d p (SysRead.amount x (row p)) ∧
    Issuer pin s k (k+d) p wr xs i j := by
  have change := changed hit.2
  rw [Nat.add_sub_cancel_left] at change
  obtain ⟨past,actual,bytes⟩ := h.commit st (tree.frame (usedPages prior))
    args.len args.ptr tick inv change
  have step' : Rings.Step s k (k+d-k) := by rw [Nat.add_sub_cancel_left]; exact step
  obtain ⟨_,rfl,rfl⟩ := commitUnique step' hit actual
  exact ⟨rfl,rfl,scalarIssuer first (Nat.lt_trans before past) call ep number gap id bytes⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
