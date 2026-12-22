import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.AssemblyStrongDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Avoid
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.LoaderBoundary (Avoids AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.SlotModel

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}
  {P : Addr → Prop} {S : Addr → Form → Prop}

abbrev Bare (P : Addr → Prop) := AvoidCert P Mx.Fixed

def BareCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, Bare P n x Q ∧ Matches x (view c)

theorem bareNormal (inp : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (Logged P w e sig) (Resume.Eligible sig) (BareCursor P w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) h clear (atSite.symm ▸ site.site) guard'
    rw [eq] at res
    have ret : Retirement w e sig k a c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.site,guard',tracked,t,issue,svc⟩
    rw [eq] at issue
    exact ⟨n,c,o,rfl,edge,logged inp ret issue svc (safe _) site.stable,
      ⟨post,ret.kernel seg,kept.trans ret.kept,
        data.trans ret.data,(ret.mxcsrOf site.stable).trans mx,_,cont _,(mt.apply _).trans res⟩,
      carry⟩

theorem Logged.strong (h : Logged P w e sig i a c o) (base : PlatformState) :
    Direct.Assembly.Slice.StrongTick w e sig base i a c o :=
  Direct.Assembly.Slice.StrongTick.ofKernel
    ⟨SlotModel.SysTransition.DispatchStep.tick (Or.inr h.kernel) h.control,
      KeyHandoff.GuardCheck.dispatch (Or.inr h.kernel)⟩ h.kernel h.safe

end Kernel.Proofs.Registry.PC.Avoid
