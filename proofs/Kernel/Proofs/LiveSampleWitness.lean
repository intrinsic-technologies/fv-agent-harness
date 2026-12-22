import Kernel.Proofs.LiveCertificate
import Kernel.Proofs.Sampled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Live
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {pc : Addr} {op : Form} {k : Nat} {a c : PlatformState} {o : StepObs}

structure Witness (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (op : Form) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  ip : a.cpu.RIP = pc
  clear : ¬ Resume.Pending (raiseSignal (sig k) a)
  edge : Edge e sig k a c o
  result : Matches ((op.eval (view a) (reading e sig op k a)).apply (view a)) (view c)
  tracked : Tracked w e sig k a c o
  ready : Ready w e a
  guard : op.guard (view a)
  issued : ∃ t, Issued e (raiseSignal (sig k) a) t (op.eval (view a) (reading e sig op k a)) ∧
    BusStep e (raiseSignal (sig k) a) t ∧ complete e (raiseSignal (sig k) a) t = (c,o)

theorem Witness.ofTracked (h : Ready w e a) (site : Site pc op) (ip : a.cpu.RIP = pc)
    (g : op.guard (view a)) (clear : ¬ Resume.Pending (raiseSignal (sig k) a))
    (edge : Edge e sig k a c o) (step : Tracked w e sig k a c o) :
    Witness w e sig pc op k a c o := by
  have raised := h.raise (sig k)
  have same := view_raise (sig k) a
  have atSite : (raiseSignal (sig k) a).cpu.RIP = pc := (congrArg View.pc same).trans ip
  obtain ⟨t,issue⟩ := raised.issue (op := op) clear (atSite.symm ▸ site) (same.symm ▸ g)
  have svc := issue.service raised
  have res := issue.result h.cpu.world svc
  obtain ⟨after,obs⟩ := PlatformStepResult.next.inj (svc.exactStep.symm.trans edge)
  rw [same,(raised_fields (sig k) a).2.1] at issue res
  rw [after] at res
  refine ⟨ip,clear,edge,res,step,h,g,t,issue,issue.uniform.1,?_⟩
  rw [← after,← obs]

theorem Witness.service (h : Witness w e sig pc op k a c o) :
    ∃ t, Issued e (raiseSignal (sig k) a) t (op.eval (view a) (reading e sig op k a)) ∧
      Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o := by
  obtain ⟨t,issue,_,out⟩ := h.issued
  have svc := issue.service (h.ready.raise (sig k))
  rw [out] at svc
  exact ⟨t,issue,svc⟩

theorem Witness.resultFrom {x : View} (h : Witness w e sig pc op k a c o)
    (site : Site pc op) (hx : Matches x (view a)) (g : op.guard x) :
    Matches ((op.eval x (reading e sig op k a)).apply x) (view c) := by
  have res := h.result
  rw [(site.stable hx g).2] at res
  exact (hx.apply _).trans res

theorem measure (h : Ready w e a) (site : Site pc op) (ip : a.cpu.RIP = pc)
    (g : op.guard (view a)) (clear : ¬ Resume.Pending (raiseSignal (sig k) a)) :
    ∃ c o, Witness w e sig pc op k a c o ∧ Ready w e c ∧ Resume.Carries sig k a c := by
  obtain ⟨c,o,_,edge,step,post,_,carry⟩ :=
    ordinary (op := op) h clear (ip.symm ▸ site) g
  exact ⟨c,o,Witness.ofTracked h site ip g clear edge step,post,carry⟩

end Kernel.Proofs.Direct.Live
