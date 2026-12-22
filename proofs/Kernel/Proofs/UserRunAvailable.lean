import Kernel.Proofs.UserRunPath
import Kernel.Proofs.RunNmiUser
import Kernel.Proofs.UserInstrLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure Advance (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (c : PlatformState) (i : Fin 16) (d : PlatformState) (o : StepObs) : Prop where
  edge : Edge e sig k c d o
  run : RunEdge w e sig k c d o
  control : RunControl d
  next : d.cpu.Event_Blocked.NMI_BLOCKED = false ∨
    ∃ z r, RunNmi.UserRoundTrip i w e sig k c d z o r

structure Available (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) (i : Fin 16) : Prop where
  checked : Checked w e sig b k c i
  outcome : UserGap e (raiseSignal (sig k) c) ∨ ∃ d o, Advance w e sig k c i d o

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c d : PlatformState} {i : Fin 16} {s t : BusCpu} {o : StepObs}
  {info : Exception_Info}

theorem Available.retired (h : Available w e sig b k c i) (edge : Edge e sig k c d o) :
    Advance w e sig k c i d o ∧
      ∃ t, Retired w e sig k c i t ∧ (d,o) = complete e (raiseSignal (sig k) c) t := by
  rcases h.outcome with gap | ⟨_,_,post⟩
  · exact (gap.not_retires ⟨_,_,edge⟩).elim
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (post.edge.symm.trans edge)
  obtain ⟨t,step,eq,obs⟩ := retired_iff.mp edge
  exact ⟨post,t,h.checked.attempt.retired step,Prod.ext eq obs⟩

theorem Checked.serial (h : Checked w e sig b k c i)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (step : BusStep e (raiseSignal (sig k) c) t)
    (free : t.Event_Blocked.NMI_BLOCKED = false) : Available w e sig b k c i := by
  have ret := h.attempt.retired step
  exact ⟨h,.inr ⟨_,_,step.retire,ret.ordinary_edge p h.source.slot (fun _ => free),
    ret.control p.boot.1,.inl free⟩⟩

theorem Raised.available (h : Raised i e (raiseSignal (sig k) c) info t)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (src : Source i c) :
    Available w e sig b k c i := by
  have raised := src.raise (sig k)
  obtain ⟨_,_,sync,step,ctrl,_⟩ := h.delivery raised
  have free := ctrl.nmi raised.free
  exact (Checked.synchronous (b := b) src p.boot.1 sync step free).serial p step free

theorem CanFetch.available (pass : CanFetch e (raiseSignal (sig k) c))
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (src : Source i c)
    (decoded : @UserInstr.StrongReplay (bindAt e (raiseSignal (sig k) c)) i
        (fetchInput (input e (raiseSignal (sig k) c)))) :
    Available w e sig b k c i := by
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  have raised := src.raise (sig k)
  obtain ⟨_,_,f⟩ := fetched decoded
  have post := f.post.1
  cases post with
  | gap tag =>
    have first := pass.actual
    have gap : UserGap e (raiseSignal (sig k) c) := raw_gap raised.slot.user.cpl raised.slot.user.cs tag
      (step_external first.1 first.2 f.run)
    exact ⟨.gap src p.boot.1 gap (fetch_gap pass raised.slot f),.inl gap⟩
  | ok _ _ _ _ ctrl =>
    obtain ⟨sync,step⟩ := fetch_normal pass f
    have free := normal_free (input e (raiseSignal (sig k) c)) ctrl raised.free
    exact (Checked.synchronous (b := b) src p.boot.1 sync step free).serial p step free
  | fault _ _ _ _ _ _ _ _ _ _ _ =>
    exact (pass.raised raised p.boot.2.1 f).available p src

theorem AtUser.interrupt (src : AtUser w sig k i c) (atK : RunSecurity.At I w e sig b k c)
    (take : TakeNmi (input e (raiseSignal (sig k) c))) : Available w e sig b k c i := by
  have h := src.ready
  obtain ⟨_,_,_,_,trip⟩ := RunNmi.userRoundTrip h.toSource atK src.conditions.precise
    h.nonCode h.flatStack src.conditions.prior take
  exact ⟨trip.checked b h.toSource,.inr ⟨_,_,trip.trip.enter,trip.runEnter,trip.handlerControl,
    .inr ⟨_,_,trip⟩⟩⟩

theorem userAvailable (src : AtUser w sig k i c)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (decode : CanFetch e (raiseSignal (sig k) c) →
      @UserInstr.StrongReplay (bindAt e (raiseSignal (sig k) c)) i
        (fetchInput (input e (raiseSignal (sig k) c)))) :
    Available w e sig b k c i := by
  have h := src.ready.toSource
  have raised := h.raise (sig k)
  rcases raised.start p.boot.2.1 with take | pass | debug | ⟨gap,sync⟩
  · exact src.interrupt (at_prefix p) take
  · exact pass.available p h (decode pass)
  · exact (debug.raised raised p.boot.2.1).available p h
  · exact ⟨.gap h p.boot.1 gap sync,.inl gap⟩

end Kernel.Proofs.Direct.UserRun
