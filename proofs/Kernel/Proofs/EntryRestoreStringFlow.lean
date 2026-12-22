import Kernel.Proofs.EntryRestoreStringDevices
import Kernel.Proofs.FlowCertProtected
import Kernel.Proofs.RegistryPCGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j n : Nat} {o : StepObs} {Q : View → Prop}
  {x y : View} {op : Form}

theorem flowES (edge : Edge e sig i b c o) (proof : FlowCert.Tracked w e sig i b c o) :
    c.cpu.ES = b.cpu.ES := by
  cases proof.evidence with
  | enter trip =>
    rw [trip.enter.cpu]
    exact LoaderBoundary.raiseES (sig i) b
  | leave trip => exact (leave trip).es
  | ordinary ready back clear cert mt =>
    cases cert with
    | @issue _ _ _ pc op site ip guard _ =>
      have eq := view_raise (sig i) b
      have ip' : (raiseSignal (sig i) b).cpu.RIP = pc :=
        (congrArg View.pc eq).trans (mt.pc.trans ip)
      have g : op.guard (view b) :=
        site.elim (fun s => (s.stable mt guard).1) (fun s => (s.stable mt guard).1)
      obtain ⟨_,iss⟩ := FlowCert.ordinaryStep (op := op) (ready.raise (sig i))
        ((raised_fields (sig i) b).2.2.2.2.1.symm ▸ back)
        clear (ip'.symm ▸ site) (eq.symm ▸ g)
      exact (LoaderBoundary.issuedFields edge iss.step iss.raw).1

omit [Kernel.Proofs.NetworkConfig] in
theorem ofResult (es : c.cpu.ES = b.cpu.ES)
    (post : LoaderBoundary.KeepsDirection (view b) Q y) (mt : Matches y (view c)) :
    StringStep b c :=
  ⟨es,(congrArg dfBit mt.flags).trans post.2⟩

theorem guarded (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : PC.Guard n (view b) (LoaderBoundary.KeepsDirection (view b) Q)) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ Live.Ready w e c ∧ ∃ y, Q y ∧ Matches y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  apply (PC.followGuard (i := i) (sig := sig) he h cert).history.weaken
  rintro j c ⟨path,_,live,_,post,mt,fr⟩
  have es := path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ step => (quietES step.1.1).trans prev)
  exact ⟨ofResult es post mt,live,_,post.1,mt,fr⟩

theorem flow (phase : FlowCert.Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : phase.pre b) (back : FlowCert.DmaBacked b.cpu.external)
    (cert : PC.GuardPath n (view b) (LoaderBoundary.KeepsDirection (view b) Q)) :
    Resume.PlanCost e sig (PC.protect (FlowCert.Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ Live.Ready w e c ∧ phase.pre c ∧
        FlowCert.DmaBacked c.cpu.external ∧ ∃ y, Q y ∧ Matches y (view c) ∧
          Frame phase.kept y.ram c.cpu.external) := by
  apply (FlowCert.followProtected (i := i) (sig := sig) phase he h pre back cert).history.weaken
  rintro j c ⟨path,_,live,after,mem,_,post,mt,fr⟩
  have es := path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev edge step => (flowES edge step.1.1).trans prev)
  exact ⟨ofResult es post mt,live,after,mem,_,post.1,mt,fr⟩

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
