import Kernel.Proofs.FlowCertTransportEarlyGroup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open NicBar.Header
open EntryRestore.Handoff (quietES)
open EntryRestore.Nic.Link (counter)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.Header.Sites.emptyGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p : Addr} {op : UInt8} {up : Bool}

variable {pc more stop : Addr}

theorem emptyOwnerKept (code : Header.Route p pc more stop op) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = markPc p) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 4 i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.RIP = stop ∧ y.cpu.GPR = emptyRegs x.cpu.GPR) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.Header.Sites.emptyGuard (v := view x) code.toSites ip
  apply (groupRegistersKept (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).bind (m := 2)
  rintro k a ⟨part,u,⟨next,regs,_⟩,mt⟩
  obtain ⟨d,tail⟩ := code.validate.tail
  have eq : a.cpu.GPR = emptyRegs x.cpu.GPR := mt.regs.trans regs
  have si : a.cpu.GPR[6] = 0 := by simp [eq,emptyRegs]
  have endCert := Local.Kernel.Proofs.Direct.NicBar.groupRejectGuard (v := view a) tail (mt.pc.trans next) si
  apply (groupRegistersKept (i := k) (sig := sig) he part.ready endCert (fun _ post => post.2.2)).weaken
  rintro j y ⟨last,z,⟨addr,same,_⟩,matchesY⟩
  exact ⟨part.trans last,matchesY.pc.trans addr,matchesY.regs.trans (same.trans eq)⟩

theorem headerPlanKept (code : Header.Route p pc more stop op) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (pre : Start p op h up x) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Iteration w e sig p pc more stop op h up i x) := by
  apply (headerProbeKept code.toSites (i := i) (sig := sig) he ready pre).plan.bind
  intro k a look
  rcases look.route with ⟨ip,empty⟩|⟨ip,used,flags⟩
  · apply (emptyOwnerKept code (i := k) (sig := sig) he look.ready ip).plan.weaken
    rintro j y ⟨last,pc',regs⟩
    obtain ⟨run,paid⟩ := look.control.state.throughQuiet last.path
    exact ⟨last.ready,look.string.trans last.string,look.control.trans run,paid.trans look.credits,
      k,a,look,.inl ⟨last,pc',regs,empty⟩⟩
  apply (readGroupKept code.toSites he pre look ip used flags).plan.bind
  intro l z read
  apply (groupPlanKept code.validate (i := l) (sig := sig) he read.ready read.input).weaken
  intro j y post
  exact ⟨post.ready,look.string.trans (read.string.trans post.string),
    look.control.trans (read.control.trans post.control),post.credits.trans
      (read.credits.trans look.credits),k,a,look,.inr ⟨l,z,read,post⟩⟩

end Kernel.Proofs.Direct.NetRun.Early
