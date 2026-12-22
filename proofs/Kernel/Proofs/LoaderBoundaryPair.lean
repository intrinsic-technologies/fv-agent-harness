import Kernel.Proofs.LoaderBoundaryReplay
import Kernel.Proofs.BootContinuationSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {sig : SignalSchedule}
  {i : Nat} {p pc : Addr} {op : Form} {q : BusCpu} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Inputs.regular (hw : valid w) (h : Inputs p) : BootPair.regular w p := by
  rcases h with old | area
  · exact BootPair.regularSupport hw (.inr (.inr old))
  refine ⟨.inl ?_,Footprint.mmio hw p (.inr area)⟩
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold RoleLoader.Area at area
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem CpuInput.perturbed [inst : Bindings] (h : CpuInput q)
    (hw : valid w) (st : UInt8) (older : Events) (fr : Frame (BootPair.regular w) q.external.ram m) :
    CpuInput (UserInstr.perturb q st m older) := by
  let s := UserInstr.perturb q st m older
  have core : Core inst s :=
    h.armed.model.transfer rfl (fr.mono fun _ hp => BootPair.regularSupport hw (.inr (.inl hp)))
  have a := h.armed.cpu
  have r := h.armed.ready
  have f := core.machine.env.features s
  exact ⟨⟨⟨a.cs,a.efer,a.cr4,a.debug,a.aet⟩,
    ⟨r.event,r.active,r.sti,r.movss,r.singleStep,r.taskSwitch,r.breakpoint,r.busLock,
      r.tf,r.rf,r.repeatClear,r.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,core⟩,
    h.code.frame (fr.mono fun _ hp => BootPair.regularSupport hw (.inl hp)),
    h.present.frame (fr.mono fun _ => Inputs.regular hw)⟩

theorem Ready.reexec (h : Ready w e b) (clear : ¬ Resume.Pending b)
    (site : Site pc op) (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) :
    ∃ t, BusStep e b t ∧ BootPair.Reexec w e b t := by
  letI : Bindings := bindAt e b
  let q := input e b
  have cpu := h.cpuInput clear
  have enc : Encoded b.cpu.RIP op.bytes := ip.symm ▸ site.bytes
  obtain ⟨allowed,t,step,bk,first⟩ := site.checked b.tsc rfl q cpu h.cpu.vmx enc guard
  refine ⟨t,step,?_⟩
  intro older m status fr
  let v := UserInstr.perturb q status m older
  have alternate : CpuInput v := cpu.perturbed h.cpu.world status older fr
  have frame : Frame (BootPair.regular w) b.cpu.external m := fr
  have same : Matches (view b) (project v) :=
    ⟨rfl,rfl,rfl,frame.mono fun _ => Inputs.regular h.cpu.world⟩
  obtain ⟨g,eq⟩ := site.stable same guard
  obtain ⟨_,u,run,book,other⟩ := site.checked b.tsc rfl v alternate h.cpu.vmx enc g
  rw [eq] at other
  refine ⟨u,run,BootPair.Replayed.ofEffect first other ?_ (fun bus => (allowed.log bus).2)
    (fun p hp => allowed.keep m p (fun work =>
      hp (Inputs.regular h.cpu.world (.inl work.input)))) fr⟩
  change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
  rw [book,bk]
  exact site.trace (eraseBus q) older

theorem Ready.modelReplay (h : Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Site pc op) (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) :
    BootPair.ModelReplay w e sig i b := by
  have eq := view_raise (sig i) b
  obtain ⟨_,_,xs⟩ := (h.raise _).reexec clear site
    ((congrArg View.pc eq).trans ip) (eq.symm ▸ guard)
  intro s source start model J a ctx
  exact BootPair.ModelReplay.reexec xs ctx

end Kernel.Proofs.Direct.LoaderBoundary
