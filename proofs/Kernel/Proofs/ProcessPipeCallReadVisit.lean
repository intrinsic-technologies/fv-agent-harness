import Kernel.Proofs.ProcessPipeCallReadOrigin
import Kernel.Proofs.ProcessPipeCallAttempt
import Kernel.Proofs.ProcessRingsLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {b start a c : PlatformState} {sp ret : Addr} {u l t : Nat} {i q : Fin 16}
  {x : View} {s : TraceStates} {p : ProcessView.Rings.Pipe} {o : StepObs}

theorem ReadPhase.code
    (path : Span e sig (ReadPhase C K w e sig b start i q sp ret u x) u a l c) :
    Span e sig (CodeCheck (fun _ => False)
      (target x.ram i x.regs[2] (SysRead.amount x q)) w e sig (fun _ _ _ _ => True)) u a l c := by
  refine path.map ?_
  intro _ _ _ _ _ h
  rcases h with full | ⟨_,_,_,_,_,_,_,_,edge,_,_⟩
  · exact ⟨⟨full.1.1,trivial⟩,full.2⟩
  exact ⟨⟨edge.1.1,trivial⟩,edge.2⟩

theorem ReadPhase.changed (hw : valid w)
    (step : ReadPhase C K w e sig b start i (row p) sp ret u x t (s t) (s (t+1)) o)
    (ne : ProcessView.Rings.count s (t+1) p ≠ ProcessView.Rings.count s t p) :
    ReadInProgress C K w e sig b start i (row p) sp ret u x t (s t) (s (t+1)) o := by
  rcases step with full | hit
  · have keep := trap_keep full.1.1.1 hw (fun _ _ mem hp => full.1.2.1.1.1 _ _ mem hp.phys)
    have qt := quiet_of_rows (s := s) (t := t) (p := p)
      (keep.mono fun _ hp => BootRows.park hp)
    exact (ne qt.cnt).elim
  exact hit

theorem ReadPhase.progress (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u)
    (path : Span e sig (ReadPhase C K w e sig b start i (row p) sp ret u x)
      u (traceWith e sig b u) l c)
    (lo : u ≤ t) (hi : t < l)
    (change : ProcessView.Rings.count (traceWith e sig b) (t+1) p ≠
      ProcessView.Rings.count (traceWith e sig b) t p) :
    ReadInProgress C K w e sig b start i (row p) sp ret u x t (traceWith e sig b t)
      (traceWith e sig b (t+1)) (obsWith e sig b t) :=
  ReadPhase.changed hw ((publicAttempt sim cov path).2.2 t lo hi) change

theorem ReadPhase.once (hw : valid w) (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b u)
    (path : Span e sig (ReadPhase C K w e sig b start i (row p) sp ret u x)
      u (traceWith e sig b u) l c) (st : SysRead.Stack sp) :
    OneChange (traceWith e sig b) p (SysRead.available x.ram (row p))
      (SysRead.available x.ram (row p) - SysRead.amount x (row p)) u l := by
  refine ReadInProgress.once (C := C) (K := K) (w := w) (e := e) (sig := sig)
    (b := b) (start := start) (i := i) (ret := ret) st ?_
  intro t lo hi change
  exact ⟨_,ReadPhase.progress hw sim cov path lo hi change⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
