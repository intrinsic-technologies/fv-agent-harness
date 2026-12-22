import Kernel.Proofs.SysTransitionHandoff
import Kernel.Proofs.UserStateService
import Kernel.Proofs.SlotModelService
import Kernel.Proofs.RunEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure ReturnAt (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (i : Fin 16) (f : Addr) : Prop where
  world : valid w
  live : Service.Precise w a
  dma : a.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : a.nic.cfg.mmioBase = w.nicMmioBase
  cpu : @Schedule.Input (bindAt e a) (input e a)
  system : UserState.System a.cpu
  image : UserState.Image a.cpu.external
  root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i
  vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation
  cs : kernelCode a.cpu.CS
  ss : a.cpu.SS = DescriptorRead.kss
  pc : a.cpu.RIP = 0x207159
  target : (regRcx a.cpu).toNat < 2^47
  flags : a.cpu.GPR[11] = sanitize f

variable {w : InitialWorld} {e : PlatformEnv} {a b : PlatformState}
  {i : Fin 16} {f : Addr} {sig : SignalSchedule} {k : Nat}

abbrev observed (e : PlatformEnv) (a : PlatformState) :=
  (complete e a (leave (input e a))).2

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnAt.ready (h : ReturnAt w e a i f) : ReturnReady (input e a) := by
  letI : Bindings := bindAt e a
  exact ready_of_slot h.cpu h.system h.cs h.ss h.target

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnAt.bus (h : ReturnAt w e a i f) : BusStep e a (leave (input e a)) :=
  (uniform_sysret h.cpu h.ready h.pc).1

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnAt.serviced (h : ReturnAt w e a i f) :
    Nmi.LiveServiced w e a (leave (input e a)) (resumed e a) (observed e a) := by
  refine SlotModel.liveService h.world h.live h.dma h.bar (uniform_sysret h.cpu h.ready h.pc)
    ?_ (.inr rfl) (Frame.refl _) rfl NoPort.same
  rcases h.cs with hc|hc <;> rw [hc] <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnAt.control (h : ReturnAt w e a i f) : RunControl (resumed e a) := by
  have p : Preserved w a (leave (input e a)) := leave_preserved (f := f) h.flags
  exact ⟨p.text,p.masked⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnAt.slot (h : ReturnAt w e a i f) : UserState.OnSlot i (resumed e a) :=
  letI : Bindings := bindAt e a
  post_slot (f := f) h.ready h.flags h.cpu.armed.ready.active h.vmx h.root h.system
    h.image (UserState.service_frame h.world h.bus.retire h.bus.ram h.dma h.bar)

omit [Kernel.Proofs.NetworkConfig] in
theorem sysret_no_delivery (e : PlatformEnv) (b : PlatformState) (signal : Option AsyncSignal) :
    ¬ Resume.Delivered b (resumed e (raiseSignal signal b)) := by
  rintro ⟨clear,set⟩
  change (raiseSignal signal b).cpu.Event_Blocked.NMI_BLOCKED = true at set
  rw [(raised_fields signal b).2.2.2.2.2.2.2.2.1,clear] at set
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem ReturnAt.tracked (h : ReturnAt w e (raiseSignal (sig k) b) i f) :
    Live.Tracked w e sig k b (resumed e (raiseSignal (sig k) b))
      (observed e (raiseSignal (sig k) b)) := by
  have svc := h.serviced
  refine ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    svc.cfg.trans (congrArg NicState.cfg (raised_fields (sig k) b).1),
    fun delivered => (sysret_no_delivery e b (sig k) delivered).elim⟩
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  exact device_frame_on svc.exactStep h.bus.ram h.dma h.bar (fixed_disjoint h.world)

omit [Kernel.Proofs.NetworkConfig] in
theorem sysret_live (h : ReturnAt w e (raiseSignal (sig k) b) i f) :
    let a := raiseSignal (sig k) b
    let c := resumed e a
    let o := observed e a
    Kernel.Proofs.Checked.Platform.step e a = .next c o ∧ RunEdge w e sig k b c o ∧ RunControl c ∧
      UserState.OnSlot i c ∧ UserRoles c.cpu ∧ Service.Precise w c ∧
      c.cpu.RIP = regRcx a.cpu ∧ c.cpu.GPR = a.cpu.GPR ∧
      c.cpu.RFLAGS = returnFlags (sanitize f) ∧ storesAt e a = [] :=
  ⟨h.serviced.exactStep,RunEdge.live h.tracked,h.control,h.slot,post_roles h.ready,
    h.serviced.precise,rfl,rfl,leave_flags (s := input e _) h.flags,h.bus.stores⟩

end Kernel.Proofs.Direct.SysTransition
