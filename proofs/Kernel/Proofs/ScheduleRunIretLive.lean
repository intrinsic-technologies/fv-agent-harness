import Kernel.Proofs.ScheduleRunIret
import Kernel.Proofs.ScheduleRunSanitize
import Kernel.Proofs.ScheduleRunBasePlan
import Kernel.Proofs.BootContinuationInterrupt
import Kernel.Proofs.SlotModelReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure AtIret (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (ip usp fl : Addr) : Prop where
  ready : SlotModel.Ready w e a
  clear : ¬ Resume.Pending a
  pc : a.cpu.RIP = 0x2071c6
  ret : AtReturn (input e a) ip usp fl
  order : InterruptBuffer.Ordered (bindAt e a)

variable {s : BusCpu} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b : PlatformState} {ip usp fl : Addr}

def retired (s : BusCpu) (ip usp fl : Addr) : BusCpu :=
  RunNmi.invalidate {s with
    RIP := ip
    Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64
    CS := RunNmi.ucs
    SS := RunNmi.uss
    CPL := 3
    RFLAGS := RunNmi.iretFlags s.RFLAGS fl
    GPR := Vector.set s.GPR (gprIndex 4) usp
    Branch_Taken := true
    oracle := oracleSkip s.oracle 4384
    traceEventsRev := List.replicate 7 ("isa.memory","load") ++ s.traceEventsRev
    Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}
    Repeat_String_RF_Pending := false
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Concurrent_Exception := {s.Concurrent_Exception with valid := false}
    Default_Error_Code := 0
    Committed_To_Task_Switch := false
    Saving_Task_State_During_Task_Switch := false
    CET_Tracker_Updated := false}

omit [Kernel.Proofs.NetworkConfig] in
theorem leave_eq (s : BusCpu) (ip usp fl : Addr) : leave s ip usp fl = retired s ip usp fl := by
  simp only [leave,RunNmi.returnUser,Nmi.popState,Nmi.returnLoads,Nmi.unblocked,Nmi.prepareReturn,
    InterruptFrame.afterReads,dataAccess,DescriptorRead.afterLinear,afterFetches,beforeFetch,
    resetStepFields,RunNmi.registers,oracleSkip_oracleSkip,retired]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem retire [inst : Bindings] (cpu : Input s) (pc : s.RIP = 0x2071c6)
    (h : AtReturn s ip usp fl) (ord : InterruptBuffer.Ordered inst) :
    X86.Machine.step s = some (.next (retired s ip usp fl)) := by
  rw [← leave_eq]
  exact iret_step cpu pc h ord

abbrev result (e : PlatformEnv) (a : PlatformState) (ip usp fl : Addr) :=
  retired (input e a) ip usp fl

abbrev resumed (e : PlatformEnv) (a : PlatformState) (ip usp fl : Addr) :=
  (complete e a (result e a ip usp fl)).1

abbrev observed (e : PlatformEnv) (a : PlatformState) (ip usp fl : Addr) :=
  (complete e a (result e a ip usp fl)).2

theorem AtIret.of_popped {x : View} {m : Ram} (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp fl) (low : ip.toNat < 2^47) :
    AtIret w e (raiseSignal (sig k) b) ip usp fl := by
  let a := raiseSignal (sig k) b
  have ma : Matches x (view a) := by rw [show view a = view b from view_raise _ _]; exact mt
  have sp : (view a).regs[4] = 0x123ffd8 := by rw [ma.regs,p.sp]
  have ka := state.raise (sig k)
  have ra := ready.raise (sig k)
  exact ⟨ra,clear,ma.pc.trans p.pc,
    .of_slot ra ka.segments ka.data (stack.frame ma.mem) sp low,
    InterruptBuffer.ordered env a.tsc⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AtReturn.region (h : AtReturn s ip usp fl) (u : Uart.Bus) (trace : Events)
    (hf : Frame InterruptReplay.Region s.external.ram u.ram) :
    AtReturn {s with external := u, traceEventsRev := trace} ip usp fl := by
  have tab := h.tables
  exact ⟨h.stack.frame (hf.mono fun _ hp => .inl (.inr (.inr hp))),h.sp,h.low,
    ⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed.frame (hf.mono fun _ hp => .inr (.inl hp))⟩,
    h.cs,h.ss,⟨h.data.ds,h.data.es,h.data.fs,h.data.gs,h.data.fsBase,h.data.gsBase⟩,
    h.vmx,h.nt⟩

theorem AtIret.bus (h : AtIret w e a ip usp fl) : BusStep e a (result e a ip usp fl) := by
  letI : Bindings := bindAt e a
  exact retire (h.ready.cpuInput h.clear) h.pc h.ret h.order

theorem AtIret.uniform (h : AtIret w e a ip usp fl) :
    InterruptReplay.Uniform e a (result e a ip usp fl) := by
  letI : Bindings := bindAt e a
  refine InterruptReplay.leaveUniform h.bus rfl ?_
  intro m st hf
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  have cpu := (h.ready.cpuInput h.clear).onRegion u hf
  exact ⟨_,retire cpu h.pc (h.ret.region u a.cpu.traceEventsRev hf) h.order,rfl,rfl⟩

theorem AtIret.reexec (h : AtIret w e a ip usp fl) :
    BootPair.Reexec w e a (result e a ip usp fl) := by
  letI : Bindings := bindAt e a
  intro older m st fr
  have hf : Frame InterruptReplay.Region a.cpu.external m :=
    fun p hp => fr p (BootPair.regularInterrupt h.ready.world hp)
  have cpu := (h.ready.cpuInput h.clear).perturbed st older (hf.mono fun _ hp => .inl hp)
  have ret := h.ret.region ⟨m,st,[],[]⟩ (a.cpu.traceEventsRev ++ older) hf
  exact ⟨_,retire cpu h.pc ret h.order,BootPair.Replayed.readOnly st older rfl fr⟩

theorem AtIret.modelReplay (h : AtIret w e (raiseSignal (sig k) b) ip usp fl) :
    BootPair.ModelReplay w e sig k b := BootPair.ModelReplay.reexec h.reexec

theorem AtIret.serviced (h : AtIret w e a ip usp fl) :
    Nmi.LiveServiced w e a (result e a ip usp fl) (resumed e a ip usp fl) (observed e a ip usp fl) :=
  SlotModel.liveService h.ready.world h.ready.precise h.ready.dma h.ready.bar h.uniform
    h.ready.core.rpl (.inr rfl) (.refl _) rfl ⟨List.replicate 7 "load",rfl⟩

theorem AtIret.tracked (h : AtIret w e (raiseSignal (sig k) b) ip usp fl) :
    let a := raiseSignal (sig k) b
    Live.Tracked w e sig k b (resumed e a ip usp fl) (observed e a ip usp fl) := by
  have svc := h.serviced
  refine ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    svc.cfg.trans (congrArg NicState.cfg (raised_fields (sig k) b).1),?_⟩
  · rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact svc.fixedFrame h.ready.world (Frame.refl _)
  · intro delivered
    have bad : false = true := delivered.2
    contradiction

theorem AtIret.control (before : SlotModel.Ready w e b)
    (h : AtIret w e (raiseSignal (sig k) b) ip usp fl) :
    let a := raiseSignal (sig k) b
    Control w e sig k b (resumed e a ip usp fl) (observed e a ip usp fl) :=
  ⟨before,h.clear,h.tracked,h.modelReplay,InterruptReplay.leave_stores h.bus rfl,
    _,h.serviced,rfl⟩

end Kernel.Proofs.Direct.Schedule.UserReturn
