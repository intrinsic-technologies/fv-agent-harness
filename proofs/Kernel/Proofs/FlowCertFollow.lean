import Kernel.Proofs.FlowCertPhase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {op : Form}
variable {sig : SignalSchedule} {i n : Nat} {stage : Phase w} {x : View} {Q : View → Prop}

theorem advance (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Site b.cpu.RIP op ∨ DmaSite b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ c o sample, Edge e sig i b c o ∧ Live.Tracked w e sig i b c o ∧
      Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
      Matches ((op.eval (view b) sample).apply (view b)) (view c) ∧
      Frame stage.kept ((op.eval (view b) sample).apply (view b)).ram c.cpu.external ∧
      Resume.Carries sig i b c := by
  let a := raiseSignal (sig i) b
  have ha : Live.Ready w e a := h.raise (sig i)
  have viewEq : view a = view b := view_raise (sig i) b
  have memEq : a.cpu.external = b.cpu.external := (raised_fields (sig i) b).2.2.2.2.1
  have pc : a.cpu.RIP = b.cpu.RIP := congrArg View.pc viewEq
  have backing : DmaBacked a.cpu.external := memEq.symm ▸ back
  obtain ⟨t,issue⟩ := ordinaryStep (op := op) ha backing clear
    (pc.symm ▸ site) (viewEq.symm ▸ guard)
  let sample := sampleAt (input e a) op.bytes.length a.tsc
  let d := op.eval (view a) sample
  have svc := issue.service
  have raw : Realizes (input e a) t d := issue.raw
  have ram : t.external.ram = d.write.ram a.cpu.external := by
    rw [raw.bus,Write.projection]; rfl
  have backed : DmaBacked t.external.ram := ram.symm ▸ backing.write d.write
  obtain ⟨next,frame⟩ := stage.tick (stage.raise pre _) issue.step svc issue.bar
  have edge : Edge e sig i b (complete e a t).1 (complete e a t).2 := svc.exactStep
  have ev : (complete e a t).1.cpu.Current_Event = a.cpu.Current_Event := by
    rw [svc.cpu]
    exact congrArg (·.Current_Event) raw.fixed
  refine ⟨_,_,sample,edge,
    ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
      edge.timing.2.2.1,?_⟩,issue.post,next,backedAfter svc issue.step backed,?_,?_,
      fun pending => ev.symm.trans pending⟩
  · rw [← memEq]
    exact svc.fixedFrame h.cpu.world issue.fixed
  · intro del
    exact Bool.noConfusion (issue.post.cpu.free.symm.trans del.2)
  · rw [← viewEq]
    refine ⟨Eq.trans (congrArg (·.RIP) svc.cpu) raw.pc,
      Eq.trans (congrArg (·.GPR) svc.cpu) raw.regs,
      Eq.trans (congrArg (·.RFLAGS) svc.cpu) raw.flags,?_⟩
    change Frame Inputs (d.write.ram a.cpu.external) _
    rw [← ram]
    exact svc.frame.mono fun _ hp => (Inputs.stable h.cpu.world hp).2
  · rw [← viewEq]
    change Frame stage.kept (d.write.ram a.cpu.external) _
    rw [← ram]
    exact frame

end Kernel.Proofs.Direct.FlowCert
