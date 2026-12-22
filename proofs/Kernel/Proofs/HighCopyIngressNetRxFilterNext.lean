import Kernel.Proofs.IngressRunMaskPlan
import Kernel.Proofs.LiveEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions IngressFilter
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y l r : PlatformState} {i : Nat} {o s : StepObs}

theorem InFilter.next (h : InFilter w e rx sig b i x y) (he : EnvValid c6iMetalLayout e)
    (left : Edge e sig i x l o) (right : Edge (withRx e rx) sig i y r s)
    (away : ¬ MaskPC x y) : InFilter w e rx sig b (i+1) l r := by
  have actual {a z : PlatformState} {u v : StepObs}
      (p : Edge e sig i x a u) (q : Edge (withRx e rx) sig i y z v)
      (after : InFilter w e rx sig b (i+1) a z) : InFilter w e rx sig b (i+1) l r := by
    obtain ⟨eqL,_⟩ := PlatformStepResult.next.inj (left.symm.trans p)
    obtain ⟨eqR,_⟩ := PlatformStepResult.next.inj (right.symm.trans q)
    rw [eqL,eqR]
    exact after
  cases h with
  | masking m => exact (away m.atIp).elim
  | paused _ p q back => exact actual p.live.edge q.live.edge (.masking back)
  | @checking ps cmp =>
    cases ps with
    | nil => exact (away cmp.finish.state.atIp).elim
    | cons pc ps =>
      cases cmp with
      | interrupted _ p q back => exact actual p.live.edge q.live.edge (.checking back)
      | run read same flag lx ry aligned =>
        have pend := aligned.pending
        by_cases go : Resume.Pending (raiseSignal (sig i) x)
        · have hr := lx.ready.raise (sig i)
          obtain ⟨mid,a,_,_,p⟩ := SlotModel.kernelHandler (sig := sig) (k := i) he
            lx.ready.toReady lx.state.segments lx.erase.current.2 ⟨go,hr.free,hr.run.movss⟩
          obtain ⟨aux,z,_,_,q,_⟩ := RunNmi.filterOther p he ry.ready.toReady ry.state.segments
            ry.erase.current.2 pend.mp
          have back : Comparing w e rx sig b (pc :: ps) (i+2) a z :=
            .run read same flag (lx.resume p).2.2 (ry.resume q).2.2 (aligned.resume p q)
          have cut : Comparing w e rx sig b (pc :: ps) (i+1) mid aux :=
            .interrupted (RunNmi.slotInterruptBacked (.enter p) (PrivateBacked.high lx.ready))
              (.leave p) (.leave q) back
          exact actual p.trip.enter q.trip.enter (.checking cut)
        · have clear : ¬ Resume.Pending (raiseSignal (sig i) y) := by
            rw [Resume.pending_raised,← pend,← Resume.pending_raised]
            exact go
          obtain ⟨a,_,lc,lp,ln,_⟩ := lx.advance go
          obtain ⟨z,_,rc,rp,rn,_⟩ := ry.advance clear
          have after : Comparing w e rx sig b ps (i+1) a z :=
            .run read same flag lp rp (ln.aligned rn (aligned.raise (sig i)))
          exact actual lc.kernel.edge rc.kernel.edge (.checking after)

end Kernel.Proofs.Direct.RunIngress
