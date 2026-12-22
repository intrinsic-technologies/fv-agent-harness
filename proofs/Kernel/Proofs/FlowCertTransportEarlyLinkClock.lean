import Kernel.Proofs.FlowCertTransportEarlyHost
import Kernel.Proofs.FlowCertTransportEarlyPoll
import Kernel.Proofs.NicBarLinkClock

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem Local.Kernel.Proofs.Direct.NicBar.payloadSite {pc : Addr} {f : Form}
    (site : Direct.Site pc f) (len : 0 < f.bytes.length) (first : f.bytes[0]? ≠ some 0x55) :
    Site Direct.Site pc f := by
  have old := _root_.Kernel.Proofs.Direct.NicBar.payloadSite site len first
  refine ⟨site,old.skip,?_⟩
  rintro rfl
  have byte := congrArg (fun bs : List UInt8 => bs[0]?) site.bytes.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using len :
    0 < (List.range f.bytes.length).length),List.getElem_range,Option.map_some] at byte
  exact first (byte.symm.trans (by decide +kernel))

variable {r : Regs} {pc ret : Addr} {Q : View → Prop}

variable [Kernel.Proofs.NetworkConfig]

theorem linkClockKept (site : NanoTime.Invocation pc ret) (ok : (pc == 0x202310) = false)
    (other : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ip : x.cpu.RIP = pc) (sp : x.cpu.GPR[4] = 0x123fe90) (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 19 i x
      (LinkClock.Called w e sig ret i x) := by
  have checked := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.invocation
    (LoaderBoundary.Direction.Checked.NanoTime.invocation site ok) other
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.guarded (x := view x)
    (s := 0x123fe78) checked ip sp (by decide) (by decide) nz
  have plan := guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply ((pcHistory plan).map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ step => step.relabel (.inl step.logged.1))).weaken
  rintro j y ⟨path,_,str,post,u,⟨tick,out⟩,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  have frame : Frame (LinkClock.outside w) x.cpu.external y.cpu.external :=
    (out.frame.mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area x.cpu.external y.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable ready.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  have eq : y.cpu.GPR = u.regs := mt.regs
  exact ⟨NicAdmin.ready_quiet ready post quiet tables,mt.pc.trans out.pc,
    by rw [eq]; exact out.regs,str,frame,quiet,tick,by rw [eq]; exact out.ax⟩

theorem linkInitialKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ip : x.cpu.RIP = 0x2091d0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 19 i x
      (LinkClock.Called w e sig 0x2091d5 i x) :=
  linkClockKept NanoTime.site2091d0 rfl (by decide) he ready ip sp nz

theorem linkRetryClockKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ip : x.cpu.RIP = 0x20928d) (sp : x.cpu.GPR[4] = 0x123fe90)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 19 i x
      (LinkClock.Called w e sig 0x209292 i x) :=
  linkClockKept NanoTime.site20928d rfl (by decide) he ready ip sp nz

theorem groupRegistersKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (cert : Guard n (view x) (LoaderBoundary.KeepsDirection (view x) Q))
    (same : ∀ u, Q u → u.ram = x.cpu.external) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) n i x
      (fun j y => GroupSpan w e sig i x j y ∧ ∃ u, Q u ∧ Matches u (view y)) := by
  have run := guarded (sig := sig) (i := i) he ready.toReady cert
  apply ((pcHistory run).map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ checked => checked.relabel (.inl checked.logged.1))).weaken
  rintro j y ⟨path,_,str,post,u,out,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  rw [same u out] at fr
  have tables := fr.mono (Q := BootPT.area) fun _ hp =>
    Inputs.stable ready.cpu.world (Inputs.tables hp)
  exact ⟨⟨NicAdmin.ready_quiet ready post quiet tables,fr,str,quiet⟩,u,out,mt⟩

theorem linkRegistersKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (cert : DirGuard n (view x) (Output pc r x.cpu.external)) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) n i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.RIP = pc ∧ y.cpu.GPR = r) := by
  apply (groupRegistersKept (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).weaken
  rintro j y ⟨part,u,⟨rip,regs,_⟩,mt⟩
  exact ⟨part,mt.pc.trans rip,mt.regs.trans regs⟩

end Kernel.Proofs.Direct.NetRun.Early
