import Kernel.Proofs.FlowCertTransportEarlyPayload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open EntryRestore.Nic.Link (checkedCost)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.LinkChecks.validate
early_guard_full Kernel.Proofs.Direct.NicBar.groupRejectGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {start pc test more stop : Addr} {op : UInt8} {up : Bool}

theorem groupInspectKept (code : GroupRoute start pc test more stop op)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (a : GroupInput start op h up x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) (checkedCost x.cpu.GPR) i x
      (fun j y => GroupSpan w e sig i x j y ∧ GroupChoice pc test op h up x y) := by
  obtain ⟨p,early,sites⟩ := code.code
  have group : x.cpu.GPR[9].toNat < 65536 := by
    rw [a.group]
    exact (ramReadU16 x.cpu.external (eventDst h)).toBitVec.isLt
  have idx : x.cpu.GPR[7].toNat < 16 := by rw [a.index]; omega
  have cert := Local.Kernel.Proofs.Direct.NicBar.LinkChecks.validate (x := view x) early sites a.ip group idx
  apply (groupRegistersKept (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.1.ram)).weaken
  rintro j y ⟨part,v,⟨out,reject⟩,mt⟩
  exact ⟨part,code.classify a (a.state.throughQuiet part.path).1 out reject mt⟩

theorem groupPlanKept (code : GroupRoute start pc test more stop op)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (a : GroupInput start op h up x) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (GroupResult w e sig pc test more stop op h up i x) := by
  apply (groupInspectKept code (i := i) (sig := sig) he ready a).plan.bind
  rintro k z ⟨part,choice⟩
  obtain ⟨run,paid⟩ := a.state.throughQuiet part.path
  obtain ⟨d,tail⟩ := code.tail
  rcases choice.route with ⟨ip,_⟩|pre|⟨ip,_,other,advanced⟩
  · have cert := Local.Kernel.Proofs.Direct.NicBar.groupRejectGuard (v := view z) tail ip choice.si
    apply (groupRegistersKept (sig := sig) (i := k) he part.ready cert (fun _ out => out.2.2)).plan.weaken
    rintro j y ⟨finish,u,⟨rip,regs,_⟩,mt⟩
    obtain ⟨last,credits⟩ := run.state.throughQuiet finish.path
    exact ⟨finish.ready,part.string.trans finish.string,run.trans last,credits.trans paid,
      k,z,part,choice,.inl ⟨mt.pc.trans rip,mt.regs.trans regs,finish⟩⟩
  · apply (payloadRouteKept code.payload (sig := sig) (i := k) he part.ready pre).plan.weaken
    rintro j y ⟨str,pass⟩
    exact ⟨pass.ready,part.string.trans str,run.trans pass.control,pass.credits.trans paid,
      k,z,part,choice,.inr ⟨pass.next,pass.regs,.inr pass⟩⟩
  · have cert := Local.Kernel.Proofs.Direct.NicBar.guardedSuccessString (v := view z) tail ip choice.si
    apply (groupRegistersKept (sig := sig) (i := k) he part.ready cert (fun _ out => out.2.2)).plan.weaken
    rintro j y ⟨finish,u,⟨rip,regs,_⟩,mt⟩
    obtain ⟨last,credits⟩ := run.state.throughQuiet finish.path
    exact ⟨finish.ready,part.string.trans finish.string,run.trans last,credits.trans paid,
      k,z,part,choice,.inr ⟨mt.pc.trans rip,mt.regs.trans regs,.inl
        ⟨finish,other,(advanced.throughQuiet finish.path).1.state⟩⟩⟩

end Kernel.Proofs.Direct.NetRun.Early
