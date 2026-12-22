import Kernel.Proofs.HighCopySilentDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a z : PlatformState} {k i j : Nat} {o : StepObs}
open X86.Helpers
open scoped X86.Machine.Hardware
namespace Silent

theorem otherEnter {c : PlatformState} {r : StepObs}
    (ctx : Context Assembly.ExecutionInvariant Assembly.IngressCondition w e rx sig b k x y)
    (same : CpuEq x y) (trip : Nmi.LiveRoundTrip w e sig k x z c o r) :
    BusStep (withRx e rx) (raiseSignal (sig k) y)
      (Nmi.enter (input (withRx e rx) (raiseSignal (sig k) y))) := by
  let l := raiseSignal (sig k) x
  let a := raiseSignal (sig k) y
  let s := input e l
  let u := (input (withRx e rx) a).external
  letI : Bindings := bindAt e l
  have lf := raised_fields (sig k) x
  have rf := raised_fields (sig k) y
  have clk : bindAt (withRx e rx) a = bindAt e l :=
    congrArg (mkStepBindings e.staticBindings)
      ((rf.2.1.trans ctx.pair.clockR).trans (lf.2.1.trans ctx.pair.clockL).symm)
  have frame : Frame UserState.Protected s.external.ram u.ram := by
    change Frame _ (raiseSignal (sig k) x).cpu.external (raiseSignal (sig k) y).cpu.external
    rw [lf.2.2.2.2.1,rf.2.2.2.2.1]
    exact RunNmi.publicTables ctx
  have backed : InterruptFrame.Backed u.ram := by
    have old : InterruptFrame.Backed (raiseSignal (sig k) x).cpu.external := trip.raisedContext.backed
    change InterruptFrame.Backed (raiseSignal (sig k) y).cpu.external
    rw [rf.2.2.2.2.1]
    rw [lf.2.2.2.2.1] at old
    exact fun p hp => (ctx.pair.extra.backing p).mpr (old p hp)
  have accept := Nmi.enabled trip.raised trip.raisedContext trip.eligible.1
  have alt : Nmi.Accept (resetStepFields {s with external := u}) :=
    ⟨⟨accept.vec.extra.transfer rfl (frame.mono fun _ hp => .inr hp) backed,
       accept.vec.fl.of_eq rfl,accept.vec.active,accept.vec.single,accept.vec.task,accept.vec.commit⟩,
     accept.err,accept.event,accept.sti,accept.mov,accept.free,accept.enable,accept.breakpt,accept.busLock⟩
  have core : EntryCore (bindAt e l) {s with external := u} :=
    trip.raised.core.transfer rfl (frame.mono fun _ hp => .inl hp)
  let runs (inst : Bindings) (fromCpu : BusCpu) : Prop :=
    letI : Bindings := inst
    X86.Machine.step fromCpu = some (.next (Nmi.enter fromCpu))
  change runs (bindAt (withRx e rx) a) (input (withRx e rx) a)
  rw [clk,← (same.raise (sig k)).bus e (withRx e rx)]
  exact Nmi.enter_step core alt

theorem flow (edge : Edge e sig k x z o) (q : FlowCert.Tracked w e sig k x z o) :
    Good w e sig k x z o := by
  cases q.evidence with
  | ordinary ready back clear cert mt =>
    cases cert with
    | @issue _ _ _ pc op site ip guard _ =>
      rcases site with site | site
      · exact quiet (.issue site (.ofTracked ready site (mt.pc.trans ip)
          (site.stable mt guard).1 clear edge q.live))
      · exact Access.good (z := z) (o := o) (.inl site) ready back clear (mt.pc.trans ip) (site.stable mt guard).1
  | leave trip => exact quiet (.leave trip)
  | enter trip =>
    intro b rx y ctx pre
    refine ⟨?_,?_⟩
    · intro user
      rw [q.ring] at user
      contradiction
    intro t u left right
    apply ctx.splitFilter left right
    intro normal
    have same : CpuEq _ _ := normal.elim And.left And.left
    exact ctx.liveEntry same pre left right (RunSecurity.bus_unique left trip.uniformEnter.1)
      (RunSecurity.bus_unique right (otherEnter ctx same trip))

instance safeFlowGuard : Safe w e sig (FlowCert.Guarded w e sig) := ⟨fun edge q => flow edge q.1⟩
instance safeAdmin : Safe w e sig (NicExec.AdminCheck w e sig) :=
  ⟨by
    rintro _ _ _ _ edge (q | q | q)
    · exact flow edge q.1
    · exact bar q
    · exact quiet q.1⟩

end Silent
end Kernel.Proofs.Direct.RunIngress
