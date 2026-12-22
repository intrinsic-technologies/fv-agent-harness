import Kernel.Proofs.RunNmiTrapIngress
import Kernel.Proofs.TrapLandingPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress SlotModel.TrapLanding
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {b c x y : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o : StepObs} {op : Form}
variable {I : Invariant} {J : Strengthening} {rx : Rx} {t u : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem shadowPrepared
    (h : let a := raiseSignal (sig k) (normalized x)
         Prepared (bindAt e a) (input e a)) :
    let a := raiseSignal (sig k) x
    Prepared (bindAt e a) (input e a) := by
  rw [normalize_raise] at h
  have ac := h.access
  have m := ac.machine
  have a := h.accept
  have v := a.vec
  have g := v.tables
  exact ⟨⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    ac.flat,ac.cpl,ac.debug,ac.boot,ac.root⟩,
    ⟨⟨⟨g.gdtr,g.idtr,g.tr,g.ldtr,g.installed⟩,v.backed,v.cs,v.stack,v.ss,v.vmx,
      v.active,v.single,v.task,v.commit⟩,a.err,a.event,a.mov,a.free,a.enable,a.breakpt,a.busLock⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem shadowReturn (mask : Masked x) (h : Replayable w e sig k (normalized x) c o) :
    Replayable w e sig k x c o := by
  obtain ⟨t,run,pre⟩ := h.issue
  rw [normalize_raise] at run
  exact ⟨h.ip,h.masked,h.fixed,t,(mask.raise _).uniform run,pre⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem shadowUniform (mask : Masked x)
    (h : SlotModel.Trap.InterruptReplay.Uniform e (normalized x) t) :
    SlotModel.Trap.InterruptReplay.Uniform e x t := by
  refine ⟨mask.bus h.1,?_⟩
  intro m st P sep same
  letI : Bindings := bindAt e x
  obtain ⟨v,hv,pair⟩ := h.2 st sep same
  exact ⟨v,(mask.instruction st m).trans hv,pair⟩

theorem shadowOrdinary (mask : Masked x)
    (h : SlotModel.Trap.Retirement w e sig k (normalized x) c o op)
    (ctx : RunIngress.Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  obtain ⟨z,issue,_⟩ := h.bus
  have run := issue.uniform
  rw [normalize_raise] at run
  have actual := shadowUniform (mask.raise _) run
  have eq := RunSecurity.bus_unique actual.1 left
  subst z
  have held := issue.frame
  rw [(raised_fields (sig k) (normalized x)).2.2.2.2.1] at held
  have kept : Frame Excluded x.cpu.external t.external.ram :=
    held.mono fun p hp hit => trapSupport p (SlotModel.Trap.Support.workspace hit) hp
  have twin := ctx.pair.twinOfReplay same kept right
    (fun st agree => actual.2 st trapSupport agree)
  refine ctx.twinAfter same left right twin ?_ (.inl ?_)
  · rw [issue.ram,(raised_fields (sig k) (normalized x)).2.2.2.2.1]
    exact pre.write _
  · exact (congrArg (fun z => z.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans
      (h.before.raise (sig k)).free

theorem landingEffects
    (h : SlotModel.TrapLanding.Checked e sig (SlotModel.Trap.Checked w e sig) k x c o)
    (ctx : RunIngress.Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  rcases h with reg | ⟨mask,_,pause | ⟨_,r⟩⟩
  · exact trapEffects reg ctx normal pre left right
  · generalize hx : normalized x = a at pause
    cases pause with
    | enter p =>
      have prepared := p.prepared
      rw [← hx] at prepared
      exact Prepared.entryEffects (shadowPrepared prepared) ctx
        (normal.elim And.left And.left) pre left right
    | leave p =>
      have blocked := p.trip.block.2
      have leave := p.toKernelTrip.replayableLeave
      rw [← hx] at blocked leave
      have eq := normal.resolve_right fun bad => Bool.noConfusion (bad.2.symm.trans blocked)
      exact ctx.liveEffects eq pre (shadowReturn mask leave) left right
  · exact shadowOrdinary mask r ctx (normal.elim And.left And.left) pre left right

end Kernel.Proofs.Direct.RunNmi
