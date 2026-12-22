import Kernel.Proofs.SlotModelTrapReplay
import Kernel.Proofs.BootContinuationSlot

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
variable {t : BusCpu} {eff : Effect} {sig : SignalSchedule} {i : Nat} {op : Form}

theorem liveService (hw : valid w) (pre : Service.Precise w b)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (step : InterruptReplay.Uniform e b t) (cs : b.cpu.CS.selector.extractLsb' 0 2 = 0)
    (priv : t.CPL = 0 ∨ t.CPL = 3)
    (keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram)
    (uart : t.external.writesRev = [])
    (log : NoPort b.cpu.traceEventsRev t.traceEventsRev) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  obtain ⟨frame,tail,post⟩ := Service.precise (e := e) (t := t) hw pre keep
  obtain ⟨rd,wr⟩ := log.empty
  have mmio := Service.precise_mmio (e := e) (t := t) hw pre keep
  exact ⟨step.1.retire,step.1.safe cs priv,step.privateOfConfig hw dma bar step.1.retire,
    step.noMmio hw,⟨rd,wr,mmio⟩,congrArg List.reverse uart,rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩

namespace Issued

variable (issue : Issued e b t eff)
include issue

theorem ram : t.external.ram = eff.write.ram b.cpu.external := by
  rw [issue.raw.bus,Write.projection]
  rfl

theorem frame : Frame (fun p => ¬ Workspace p) b.cpu.external t.external.ram := by
  rw [issue.ram]
  exact issue.allowed.keep _

theorem log : storesAt e b = eff.write.journal := by
  rw [issue.uniform.1.stores,issue.raw.bus,(issue.allowed.log _).1]
  change (eff.write.journal.reverse ++ []).reverse = _
  simp

theorem service (hw : valid w) (pre : Service.Precise w b)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (cs : b.cpu.CS.selector.extractLsb' 0 2 = 0) (priv : b.cpu.CPL = 0) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have post : t.CPL = 0 := Eq.trans (congrArg (·.CPL) issue.raw.fixed) priv
  refine liveService hw pre dma bar issue.uniform cs (.inl post)
    (issue.frame.mono fun _ => Workspace.device hw) ?_ issue.raw.port
  rw [issue.raw.bus,(issue.allowed.log _).2]
  rfl

theorem result (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Matches (eff.apply (view b)) (view c) := by
  refine ⟨Eq.trans (congrArg (·.RIP) svc.cpu) issue.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issue.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) svc.cpu) issue.raw.flags,?_⟩
  change Frame Inputs (eff.write.ram b.cpu.external) c.cpu.external
  rw [← issue.ram]
  exact svc.frame.mono fun _ hp => (Inputs.stable hw hp).2

theorem fixed (svc : Nmi.LiveServiced w e b t c o) : fixedPart c.cpu = fixedPart b.cpu := by
  rw [svc.cpu]
  exact issue.raw.fixed

theorem tables (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Frame Protected b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Workspace.tables).trans
    ((svc.region hw).mono fun _ hp => .inl (.inr (.inl hp.1)))

theorem descriptors (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Frame Descriptors.Area b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Workspace.descriptors).trans
    ((svc.region hw).mono fun _ hp => .inr (.inl hp))

theorem scratch (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Frame (NmiFrameBytes awsInterruptProfile) b.cpu.external c.cpu.external :=
  (issue.frame.mono fun _ => Workspace.scratch).trans
    ((svc.region hw).mono fun _ hp => .inr (.inr hp))

theorem backing (hw : valid w) (h : UserRun.TrapBacked b.cpu.external)
    (svc : Nmi.LiveServiced w e b t c o) : UserRun.TrapBacked c.cpu.external := by
  have p : UserRun.TrapBacked t.external.ram := by
    rw [issue.ram]
    cases eff.write with
    | none => exact h
    | store a v => exact fun p hp => memStore_isSome _ a v p (h p hp)
  exact p.frame (svc.frame.mono fun _ hp dma =>
    UserRun.trap_off_nic hw hp (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma))

end Issued

variable [Kernel.Proofs.NetworkConfig]

theorem Issued.boundary (issue : Issued e b t eff) (h : Boundary w e b)
    (svc : Nmi.LiveServiced w e b t c o) : Boundary w e c := by
  have eq := issue.fixed svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨h.world,svc.immutable h.world (h.code.frame (issue.frame.mono fun _ => Workspace.code)),
    svc.present h.world ?_,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,
    fi.trans h.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_,
    h.tables.transfer (t := input e c) eq (issue.descriptors h.world svc),
    h.backed.frame (issue.scratch h.world svc),
    (extractLsb'_rflags_of_fixedPart eq 14 (by decide) (by decide) (by decide)).trans h.nt,
    (extractLsb'_rflags_of_fixedPart eq 17 (by decide) (by decide) (by decide)).trans h.vm,
    svc.precise,svc.dma h.dma,svc.bar h.bar⟩
  · rw [issue.ram]
    exact eff.write.present h.present
  · exact executionReady_of_fixedPart h.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.event

theorem retire (h : Boundary w e b)
    (issue : Issued e (raiseSignal (sig i) b) t eff)
    (cs : (raiseSignal (sig i) b).cpu.CS.selector.extractLsb' 0 2 = 0)
    (priv : (raiseSignal (sig i) b).cpu.CPL = 0) :
    ∃ c o, Edge e sig i b c o ∧ Live.Tracked w e sig i b c o ∧
      Boundary w e c ∧ Matches (eff.apply (view b)) (view c) ∧
      Resume.Carries sig i b c ∧ Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o := by
  have ha := h.raise (sig i)
  have svc := issue.service ha.world ha.precise ha.dma ha.bar cs priv
  have post := issue.boundary ha svc
  have res := issue.result ha.world svc
  rw [view_raise] at res
  have edge : Edge e sig i b (complete e (raiseSignal (sig i) b) t).1
      (complete e (raiseSignal (sig i) b) t).2 := svc.exactStep
  have ev : (complete e (raiseSignal (sig i) b) t).1.cpu.Current_Event =
      (raiseSignal (sig i) b).cpu.Current_Event := congrArg (·.Current_Event) (issue.fixed svc)
  refine ⟨_,_,edge,⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    edge.timing.2.2.1,?_⟩,post,res,fun pending => ev.symm.trans pending,svc⟩
  · rw [← (raised_fields (sig i) b).2.2.2.2.1]
    exact svc.fixedFrame h.world (issue.frame.mono fun _ => Workspace.fixed h.world)
  · intro del
    exact Bool.noConfusion (post.free.symm.trans del.2)

theorem Issued.ready (issue : Issued e b t eff) (h : Ready w e b)
    (svc : Nmi.LiveServiced w e b t c o) : Ready w e c :=
  ⟨issue.boundary h.toBoundary svc,fun tick =>
    transfer (inst := mkStepBindings e.staticBindings tick) (t := input e c)
      (h.atTime tick) (issue.fixed svc) (issue.tables h.world svc)⟩

structure Retirement (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) (op : Form) : Prop where
  before : SlotModel.Ready w e b
  back : UserRun.TrapBacked b.cpu.external
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  site : Site b.cpu.RIP op
  guard : op.guard (view b)
  tracked : Live.Tracked w e sig i b c o
  bus : ∃ t, Issued e (raiseSignal (sig i) b) t (op.eval (view b) (reading e sig op i b)) ∧
    Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o

theorem Retirement.replays (r : Retirement w e sig i b c o op) :
    MacLog.Replays e (raiseSignal (sig i) b) := by
  obtain ⟨_,bus,_⟩ := r.bus
  exact bus.replays

theorem Retirement.kept (r : Retirement w e sig i b c o op) : Kept b c := by
  obtain ⟨_,bus,svc⟩ := r.bus
  exact (Kept.raise b _).trans (.ofFixed (bus.fixed svc) (bus.tables r.before.world svc))

theorem Retirement.fixed (r : Retirement w e sig i b c o op) :
    fixedPart c.cpu = fixedPart (raiseSignal (sig i) b).cpu := by
  obtain ⟨_,bus,svc⟩ := r.bus
  exact bus.fixed svc

theorem ordinary (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ c o, Edge e sig i b c o ∧ Retirement w e sig i b c o op ∧
      SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧
      Matches ((op.eval (view b) (reading e sig op i b)).apply (view b)) (view c) ∧
      Resume.Carries sig i b c := by
  have ha := h.raise (sig i)
  have ba : UserRun.TrapBacked (raiseSignal (sig i) b).cpu.external := by
    rw [(raised_fields (sig i) b).2.2.2.2.1]; exact back
  have viewEq := view_raise (sig i) b
  have pc : (raiseSignal (sig i) b).cpu.RIP = b.cpu.RIP := congrArg View.pc viewEq
  obtain ⟨t,bus⟩ := issue (op := op) ha ba clear (pc.symm ▸ site) (viewEq.symm ▸ guard)
  rw [viewEq,(raised_fields (sig i) b).2.1] at bus
  obtain ⟨c,o,edge,tracked,_,res,carry,svc⟩ :=
    retire (sig := sig) (i := i) h.toBoundary bus ha.core.rpl ha.core.priv
  exact ⟨c,o,edge,⟨h,back,clear,site,guard,tracked,t,bus,svc⟩,
    bus.ready ha svc,bus.backing h.world ba svc,res,carry⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Inputs.regular (hw : valid w) {p : Addr} (hp : Inputs p) : BootPair.regular w p := by
  rcases hp with reg | ist
  · exact BootPair.regularSupport hw (.inr (.inr reg))
  refine ⟨.inr (.inl ?_),outside_mmio hw _ (.inr (.inr (.inr ist)))⟩
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
  unfold Ist at ist
  omega

theorem reexec (h : SlotModel.Ready w e b) (back : UserRun.TrapBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ t, BusStep e b t ∧ BootPair.Reexec w e b t := by
  letI : Bindings := bindAt e b
  let q := input e b
  have cpu : CpuInput q := ⟨(h.cpuInput clear).armed,h.code.codeImage,.ofTrap h.present back⟩
  obtain ⟨allowed,t,step,bk,raw⟩ := site.checked b.tsc rfl q cpu h.vmx site.bytes guard
  refine ⟨t,step,?_⟩
  intro older m status fr
  let v := UserInstr.perturb q status m older
  have same := BootPair.regularFrame (y := b) h.world fr
  have mem : Frame Inputs b.cpu.external m := fun p hp => fr p (Inputs.regular h.world hp)
  have slot : Kernel.Proofs.Direct.Schedule.Input v := (h.cpuInput clear).perturbed status older same
  have alt : CpuInput v := by
    refine ⟨slot.armed,slot.code,?_⟩
    intro p hp
    change (peek m p).isSome
    rw [mem p hp]
    exact cpu.present p hp
  have mt : Matches (view b) (project v) := ⟨rfl,rfl,rfl,mem⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨_,u,run,book,other⟩ := site.checked b.tsc rfl v alt h.vmx site.bytes g
  rw [eq] at other
  refine ⟨u,run,BootPair.Replayed.ofEffect raw other ?_ (fun bus => (allowed.log bus).2)
    (fun p hp => allowed.keep m p (fun hit => hp (Inputs.regular h.world hit.input))) fr⟩
  change residue u = {residue t with traceEventsRev := (residue t).traceEventsRev ++ older}
  rw [book,bk]
  exact site.trace (eraseBus q) older

theorem Retirement.modelReplay (r : Retirement w e sig i b c o op) :
    BootPair.ModelReplay w e sig i b := by
  have back : UserRun.TrapBacked (raiseSignal (sig i) b).cpu.external := by
    rw [(raised_fields (sig i) b).2.2.2.2.1]; exact r.back
  have eq := view_raise (sig i) b
  have pc : (raiseSignal (sig i) b).cpu.RIP = b.cpu.RIP := congrArg View.pc eq
  obtain ⟨_,_,xs⟩ := reexec (op := op) (r.before.raise _) back r.clear
    (pc.symm ▸ r.site) (eq.symm ▸ r.guard)
  intro s source start model J x ctx
  exact BootPair.ModelReplay.reexec xs ctx

end Kernel.Proofs.Direct.SlotModel.Trap
