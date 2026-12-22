import Kernel.Proofs.SysTransitionNull
import Kernel.Proofs.SlotModelReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SysTransition.FromTrap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {a b : PlatformState}
  {i : Fin 16} {f : Addr} {sig : SignalSchedule} {k : Nat} {s : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Ready.replace (h : Ready s) (u : Uart.Bus) (events : Events) :
    Ready {s with external := u, traceEventsRev := events} :=
  ⟨⟨h.core.cr0,h.core.cr4,h.core.lma,h.core.sce,h.core.star,h.core.kernel,h.core.cs,
    rfl,h.core.low⟩,h.ss⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem slotReplay [inst : Bindings] (cpu : Schedule.Input s) (h : Ready s)
    (pc : s.RIP = 0x207159) (u : Uart.Bus) (im : CodeImage u.ram)
    (tables : Frame BootPT.area s.external.ram u.ram) :
    X86.Machine.step {s with external := u} =
      some (.next {leave s with external := u}) := by
  let t := {s with external := u}
  have arm : IRQ.Armed t := slot_arm cpu u s.traceEventsRev tables
  have enc : Encoded t.RIP [0x48,0x0f,0x07] := pc.symm ▸ encoded_sysret
  exact null_step arm (h.replace u s.traceEventsRev) (enc.fetch im) enc.low

omit [Kernel.Proofs.NetworkConfig] in
theorem uniform (cpu : @Schedule.Input (bindAt e a) (input e a))
    (h : Ready (input e a)) (pc : a.cpu.RIP = 0x207159) :
    InterruptReplay.Uniform e a (leave (input e a)) := by
  letI : Bindings := bindAt e a
  have enc : Encoded (input e a).RIP [0x48,0x0f,0x07] := pc.symm ▸ encoded_sysret
  have actual : BusStep e a (leave (input e a)) := null_step cpu.armed h (enc.fetch cpu.code) enc.low
  apply InterruptReplay.leaveUniform actual rfl
  intro m st fr
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨{leave (input e a) with external := u},
    slotReplay cpu h pc u (cpu.code.frame (fr.mono fun _ hi => .inl (.inl hi)))
      (fr.mono fun _ ht => .inl (.inr (.inl ht))),rfl,rfl⟩

structure At (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (i : Fin 16) (f : Addr) : Prop where
  runtime : SlotModel.Ready w e a
  clear : ¬ Resume.Pending a
  system : UserState.System a.cpu
  image : UserState.Image a.cpu.external
  root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i
  cs : a.cpu.CS = kcs
  ss : a.cpu.SS = nullDataSegment returnSS
  pc : a.cpu.RIP = 0x207159
  target : (regRcx a.cpu).toNat < 2^47
  flags : a.cpu.GPR[11] = sanitize f

theorem At.cpu (h : At w e a i f) : @Schedule.Input (bindAt e a) (input e a) :=
  h.runtime.cpuInput h.clear

theorem At.ready (h : At w e a i f) : Ready (input e a) := by
  letI : Bindings := bindAt e a
  have cpu := h.cpu
  exact ⟨⟨cpu.core.machine.cr0,cpu.core.machine.cr4,cpu.core.machine.lma,
    congrArg (·.SCE) h.system.efer,h.system.star,cpu.core.priv,.inl h.cs,rfl,h.target⟩,h.ss⟩

theorem At.bus (h : At w e a i f) : BusStep e a (leave (input e a)) :=
  (uniform h.cpu h.ready h.pc).1

theorem At.serviced (h : At w e a i f) :
    Nmi.LiveServiced w e a (leave (input e a)) (resumed e a) (observed e a) := by
  have rt := h.runtime
  exact SlotModel.liveService rt.world rt.precise rt.dma rt.bar (uniform h.cpu h.ready h.pc)
    (by rw [h.cs]; decide) (.inr rfl) (Frame.refl _) rfl NoPort.same

theorem At.roles (h : At w e a i f) : UserRoles (resumed e a).cpu := by
  have u := leave_roles h.ready.core
  exact ⟨u.cs,u.ss,u.code,u.data,u.nonstack,u.stack,u.valid,u.high,u.flat⟩

theorem At.slot (h : At w e a i f) : UserState.OnSlot i (resumed e a) := by
  letI : Bindings := bindAt e a
  have rt := h.runtime
  have mem := UserState.service_frame rt.world h.bus.retire h.bus.ram rt.dma rt.bar
  refine ⟨h.root,h.image.frame mem,h.system.transfer (post_preserves e a),
    rfl,?_,h.roles.flat,?_,h.cpu.armed.ready.active,rt.vmx⟩
  · rw [h.roles.cs]; decide
  · change (leave (input e a)).RFLAGS.extractLsb' 12 2 = _
    rw [leave_flags (s := input e a) h.flags,returned_iopl]

theorem At.tracked (h : At w e (raiseSignal (sig k) b) i f) :
    Live.Tracked w e sig k b (resumed e (raiseSignal (sig k) b))
      (observed e (raiseSignal (sig k) b)) := by
  have svc := h.serviced
  refine ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    svc.cfg.trans (congrArg NicState.cfg (raised_fields (sig k) b).1),
    fun delivered => (sysret_no_delivery e b (sig k) delivered).elim⟩
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  exact device_frame_on svc.exactStep h.bus.ram h.runtime.dma h.runtime.bar
    (fixed_disjoint h.runtime.world)

theorem At.modelReplay (h : At w e (raiseSignal (sig k) b) i f) :
    BootPair.ModelReplay w e sig k b := by
  intro boot source start model J x ctx
  have rel := ctx.rel.raise (sig k)
  let y := raiseSignal (sig k) b
  have cpu : @Schedule.Input (bindAt source (raiseSignal (sig k) x))
      (input source (raiseSignal (sig k) x)) := by
    have bind : bindAt source (raiseSignal (sig k) x) = bindAt e y := rel.bindings ctx.suffix
    rw [bind,rel.inputSuffix ctx.suffix]
    letI : Bindings := bindAt e y
    refine ⟨slot_arm h.cpu _ _ (rel.support.mono fun _ hp => .inr (.inl hp)),
      h.cpu.code.frame (rel.support.mono fun _ hp => .inl hp),?_⟩
    intro p hp
    change (peek (raiseSignal (sig k) x).cpu.external p).isSome
    rw [rel.support p (.inr (.inr hp))]
    exact h.cpu.present p hp
  have ready : Ready (input source (raiseSignal (sig k) x)) := by
    rw [rel.inputSuffix ctx.suffix]
    exact h.ready.replace _ _
  have left := uniform cpu ready (rel.matches.pc.trans h.pc)
  refine .inr ⟨_,_,left.1,h.bus,?_,fun _ => left.noMmio h.runtime.world⟩
  refine ⟨rel.trace,?_,rfl,rfl,rel.mem,rel.outside⟩
  rw [rel.inputSuffix ctx.suffix]
  rfl

end Kernel.Proofs.Direct.SysTransition.FromTrap
