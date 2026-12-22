import Kernel.Proofs.RunNmiUser
import Kernel.Proofs.RunNmiKernelTrip
import Kernel.Proofs.IngressRunInterrupt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {b c d x y : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16} {n : Bool}
variable {I : Invariant} {J : Strengthening} {rx : Rx} {t u : BusCpu}

theorem publicTables (ctx : Context I (Stage J) w e rx sig b k x y) :
    Frame UserState.Protected x.cpu.external y.cpu.external := by
  apply UserRun.protected_frame (i := 0)
  intro p hp
  apply Eq.symm
  apply ctx.pair.ram.1
  intro hit
  have stable := UserRun.stable_away (w := w) ctx.left.initial.1 hp
  rcases UserRun.excluded_cases hit with dma | nmi
  · exact stable.2 (.inl dma)
  · exact stable.1.2.2 nmi

theorem Prepared.ingress
    (h : let a := raiseSignal (sig k) x
         Prepared (bindAt e a) (input e a))
    (ctx : Context I (Stage J) w e rx sig b k x y)
    (same : CpuEq x y) :
    let a := raiseSignal (sig k) y
    Prepared (bindAt (withRx e rx) a) (input (withRx e rx) a) := by
  let l := raiseSignal (sig k) x
  let a := raiseSignal (sig k) y
  let v := (input (withRx e rx) a).external
  letI : Bindings := bindAt e l
  have lf := raised_fields (sig k) x
  have rf := raised_fields (sig k) y
  have clk : bindAt (withRx e rx) a = bindAt e l :=
    congrArg (mkStepBindings e.staticBindings)
      ((rf.2.1.trans ctx.pair.clockR).trans (lf.2.1.trans ctx.pair.clockL).symm)
  have frame : Frame UserState.Protected l.cpu.external v.ram := by
    change Frame _ (raiseSignal (sig k) x).cpu.external (raiseSignal (sig k) y).cpu.external
    rw [lf.2.2.2.2.1,rf.2.2.2.2.1]
    exact publicTables ctx
  have backed : InterruptFrame.Backed v.ram := by
    have old : InterruptFrame.Backed (raiseSignal (sig k) x).cpu.external := h.accept.vec.backed
    change InterruptFrame.Backed (raiseSignal (sig k) y).cpu.external
    rw [rf.2.2.2.2.1]
    rw [lf.2.2.2.2.1] at old
    exact fun p hp => (ctx.pair.extra.backing p).mpr (old p hp)
  change Prepared (bindAt (withRx e rx) a) (input (withRx e rx) a)
  rw [clk,← (same.raise (sig k)).bus e (withRx e rx)]
  exact h.replay v l.cpu.traceEventsRev
    (h.access.transfer rfl (frame.mono fun _ hp => .inl hp))
    (h.accept.vec.tables.installed.frame (frame.mono fun _ hp => .inr hp)) backed

theorem Prepared.entryEffects
    (h : let a := raiseSignal (sig k) x
         Prepared (bindAt e a) (input e a))
    (ctx : Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u :=
  ctx.runEntry same pre left right (RunSecurity.bus_unique left (uniform_enter h).1)
    (RunSecurity.bus_unique right (uniform_enter (Prepared.ingress h ctx same)).1)

theorem UserRoundTrip.replayableLeave (h : UserRoundTrip i w e sig k x d c o r) :
    Replayable w e sig (k+1) d c r := by
  refine ⟨h.handlerControl.text h.landing.1,h.handlerControl.masked,h.trackedLeave.frame,
    _,h.uniformLeave,?_⟩
  intro pre
  change PrivateBacked (raiseSignal (sig (k+1)) d).cpu.external
  rw [(raised_fields (sig (k+1)) d).2.2.2.2.1]
  exact pre

theorem KernelTrip.replayableLeave (h : KernelTrip n w e sig k x d c o r) :
    Replayable w e sig (k+1) d c r := by
  refine ⟨?_,?_,h.trackedLeave.frame,_,h.uniformLeave,?_⟩
  · rw [h.trip.delivery.rip]
    exact ⟨by decide,by decide⟩
  · rw [h.enter.cpu]
    exact enter_masked e _
  · intro pre
    unfold restoreCpu
    rw [kernelLeave_bus]
    change PrivateBacked (raiseSignal (sig (k+1)) d).cpu.external
    rw [(raised_fields (sig (k+1)) d).2.2.2.2.1]
    exact pre

omit [Kernel.Proofs.NetworkConfig] in
theorem bothRetire {f : PlatformEnv} (left : BusStep e x t) (right : BusStep f y u) :
    (retiredMemory e x).isSome = (retiredMemory f y).isSome := by
  rw [left.ram,right.ram]
  rfl

theorem Prepared.entryLocal
    (h : let a := raiseSignal (sig k) x
         Prepared (bindAt e a) (input e a))
    (ctx : Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external) :
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome ∧
      ∀ t u, BusStep e (raiseSignal (sig k) x) t →
        BusStep (withRx e rx) (raiseSignal (sig k) y) u →
        Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  refine ⟨?_,fun _ _ => Prepared.entryEffects h ctx same pre⟩
  exact bothRetire (uniform_enter h).1 (uniform_enter (Prepared.ingress h ctx same)).1

theorem returnLocal (h : Replayable w e sig k x c o)
    (ctx : Context I (Stage J) w e rx sig b k x y)
    (same : Together x y) (pre : PrivateBacked x.cpu.external) :
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome ∧
      ∀ t u, BusStep e (raiseSignal (sig k) x) t →
        BusStep (withRx e rx) (raiseSignal (sig k) y) u →
        Effects (Stage J) w e rx sig b k x y t u := by
  refine ⟨?_,fun _ _ => ctx.liveEffects same pre h⟩
  obtain ⟨t,step,_⟩ := h.issue
  obtain ⟨u,right,_⟩ := ctx.pair.twin same step
  exact bothRetire step.1 right

omit [Kernel.Proofs.NetworkConfig] in
theorem Prepared.entryBacked
    (h : let a := raiseSignal (sig k) x
         Prepared (bindAt e a) (input e a))
    (edge : Edge e sig k x d o) (pre : PrivateBacked x.cpu.external) :
    PrivateBacked d.cpu.external := by
  have step := (uniform_enter h).1
  obtain ⟨eq,_⟩ := PlatformStepResult.next.inj (edge.symm.trans step.retire)
  rw [eq]
  apply PrivateBacked.complete _ step
  rw [enter_bus]
  have f : PrivateBacked (raiseSignal (sig k) x).cpu.external :=
    (raised_fields (sig k) x).2.2.2.2.1.symm ▸ pre
  exact f.pushed _ _

end Kernel.Proofs.Direct.RunNmi
