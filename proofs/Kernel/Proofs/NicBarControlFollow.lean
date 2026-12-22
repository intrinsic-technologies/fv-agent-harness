import Kernel.Proofs.NicBarControlPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {b c d : PlatformState}
  {sig : SignalSchedule} {i n : Nat} {stage : Phase w} {Q : View → Prop} {o r : StepObs}

def ControlChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i x y o => FlowCert.Guarded w e sig i x y o ∧ ControlQuiet e sig i x y o

def ControlCursor (stage : Phase w) (e : PlatformEnv) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Live.Ready w e b ∧ stage.pre b ∧ DmaBacked b.cpu.external ∧
    ∃ x, ControlPath n x Q ∧ Matches x (view b) ∧ Frame stage.kept x.ram b.cpu.external

theorem controlNormal :
    Resume.Normal e sig (ControlChecked w e sig) (Resume.Eligible sig) (ControlCursor stage e Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,pre,back,x,proof,hx,frame⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
    have localOp : Local op := by
      intro u v m g
      exact site.guard.base.elim (fun s => s.stable m g) (fun s => s.stable m g)
    obtain ⟨guard',eq⟩ := localOp hx guard
    obtain ⟨c,o,sample,edge,step,post,after,back',res,kept,carry⟩ :=
      FlowCert.advance (op := op) (stage := stage) h pre back clear
        (atSite.symm ▸ site.guard.base) guard'
    rw [eq] at res kept
    have ram := (raised_fields (sig i) b).2.2.2.2.1
    have raisedMatch : Matches x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact hx
    have journal := site.guard.log hpc guard raised (ram.symm ▸ back) clear raisedMatch
    obtain ⟨m,ret,mem⟩ := site.retired hpc guard raised (ram.symm ▸ back) clear raisedMatch
    rw [ram] at mem
    have path := (ControlPath.issue site hpc guard cont).checked.path
    refine ⟨n,c,o,rfl,edge,⟨⟨⟨step,h.cpu.core.priv,.ordinary h back clear path hx⟩,journal⟩,
      step.quiet.2.2,m,ret,fun _ => mem⟩,
      ⟨post,after,back',_,cont sample,(hx.apply _).trans res,?_⟩,carry⟩
    exact (Write.pair (z := (op.eval x sample).write) frame).trans kept

end Kernel.Proofs.Direct.NicBar
