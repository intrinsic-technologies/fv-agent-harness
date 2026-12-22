import Kernel.Proofs.SysTransitionReturn
import Kernel.Proofs.ScheduleRunSwitch
import Kernel.Proofs.UserStateCore
import Kernel.Proofs.InterruptReplay

namespace Kernel.Proofs.Direct.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {s : BusCpu} {f : Addr} {w : InitialWorld} {e : PlatformEnv} {a : PlatformState}

structure UserRoles {σ : Type} (x : X86.State σ) : Prop where
  cs : x.CS.selector = 0x2b
  ss : x.SS.selector = 0x23
  code : x.CS.is_code = some true
  data : x.CS.is_64bit_mode_data_segment = some false
  nonstack : x.CS.is_stack = some false
  stack : x.SS.is_stack = some true
  valid : x.SS.descriptor_valid = some true
  high : x.SS.descriptor_high = Runtime.InitializedBits.ofValue 0
  flat : FlatCode64 x.CS

theorem leave_roles (h : ReturnReady s) : UserRoles (leave s) := by
  refine ⟨rfl,rfl,?_,?_,?_,rfl,rfl,rfl,returnCS_flat h.cs⟩
  · change s.CS.is_code = some true
    rcases h.cs with eq|eq <;> rw [eq] <;> rfl
  · change s.CS.is_64bit_mode_data_segment = some false
    rcases h.cs with eq|eq <;> rw [eq] <;> rfl
  · change s.CS.is_stack = some false
    rcases h.cs with eq|eq <;> rw [eq] <;> rfl

def sanitize (f : Addr) := (f &&& 0xffffffffffff8cff) ||| 2

theorem returned_bit (f : Addr) {i : Nat}
    (pos : i = 8 ∨ i = 9 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17) :
    (returnFlags (sanitize f)).getLsbD i = false := by
  unfold returnFlags sanitize
  rw [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_and]
  cases bit : f.getLsbD i <;> rcases pos with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem returned_clear (f : Addr) {i : Nat}
    (pos : i = 8 ∨ i = 9 ∨ i = 14 ∨ i = 16 ∨ i = 17) :
    (returnFlags (sanitize f)).extractLsb' i 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have eq : j = 0 := by omega
  subst j
  rw [BitVec.getLsbD_extractLsb',returned_bit f (by omega)]
  rfl

theorem returned_iopl (f : Addr) :
    (returnFlags (sanitize f)).extractLsb' 12 2 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have eq : j = 0 ∨ j = 1 := by omega
  rcases eq with rfl|rfl <;>
    rw [BitVec.getLsbD_extractLsb',returned_bit f (by decide)] <;> rfl

theorem leave_flags (r11 : s.GPR[11] = sanitize f) :
    (leave s).RFLAGS = returnFlags (sanitize f) := congrArg returnFlags r11

theorem leave_preserved (r11 : (input e a).GPR[11] = sanitize f) :
    Preserved w a (leave (input e a)) := by
  refine ⟨Frame.refl _,fun bad => ?_,?_⟩
  · change (3 : Int) = 0 at bad
    contradiction
  · rw [leave_flags r11]
    exact returned_clear f (by decide)

abbrev resumed (e : PlatformEnv) (a : PlatformState) :=
  (complete e a (leave (input e a))).1

theorem post_roles (h : ReturnReady (input e a)) : UserRoles (resumed e a).cpu := by
  have u := leave_roles h
  exact ⟨u.cs,u.ss,u.code,u.data,u.nonstack,u.stack,u.valid,u.high,u.flat⟩

theorem post_user (h : ReturnReady (input e a))
    (r11 : (input e a).GPR[11] = sanitize f)
    (active : a.cpu.Thread_Status = .THREAD_ACTIVE)
    (vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation) :
    UserState.User (resumed e a).cpu := by
  refine ⟨rfl,?_,(post_roles h).flat,?_,active,vmx⟩
  · rw [(post_roles h).cs]; decide
  change (leave (input e a)).RFLAGS.extractLsb' 12 2 = _
  rw [leave_flags r11,returned_iopl]

theorem post_preserves (e : PlatformEnv) (a : PlatformState) :
    UserState.Preserves a.cpu (resumed e a).cpu :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem post_slot {i : Fin 16} (h : ReturnReady (input e a))
    (r11 : (input e a).GPR[11] = sanitize f)
    (active : a.cpu.Thread_Status = .THREAD_ACTIVE)
    (vmx : a.cpu.VMX_Operation_Mode = .Outside_VMX_Operation)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (system : UserState.System a.cpu) (image : UserState.Image a.cpu.external)
    (mem : Frame UserState.Protected a.cpu.external (resumed e a).cpu.external) :
    UserState.OnSlot i (resumed e a) :=
  ⟨root,image.frame mem,system.transfer (post_preserves e a),post_user h r11 active vmx⟩

theorem ready_of_slot [inst : Bindings] (cpu : Schedule.Input s)
    (system : UserState.System {s with external := s.external.ram})
    (code : kernelCode s.CS) (stack : s.SS = DescriptorRead.kss)
    (low : (regRcx s).toNat < 2^47) : ReturnReady s := by
  have sce := congrArg (·.SCE) system.efer
  exact ⟨cpu.core.machine.cr0,cpu.core.machine.cr4,cpu.core.machine.lma,sce,
    system.star,cpu.core.priv,code,stack,low⟩

theorem slot_sysret [inst : Bindings] (cpu : Schedule.Input s)
    (h : ReturnReady s) (pc : s.RIP = 0x207159) :
    X86.Machine.step s = some (.next (leave s)) := by
  have enc : Encoded s.RIP [0x48,0x0f,0x07] := pc.symm ▸ encoded_sysret
  exact sysret_step cpu.armed h (enc.fetch cpu.code) enc.low

theorem slot_arm [inst : Bindings] (cpu : Schedule.Input s)
    (u : Uart.Bus) (events : Events)
    (tables : Frame BootPT.area s.external.ram u.ram) :
    IRQ.Armed {s with external := u, traceEventsRev := events} := by
  let t := {s with external := u, traceEventsRev := events}
  have core : Schedule.SlotCore inst t := cpu.core.transfer rfl tables
  have q := cpu.armed.ready
  have c := cpu.armed.cpu
  have feat := core.machine.env.features t
  exact
    ⟨⟨c.cs,c.efer,c.cr4,c.debug,c.aet⟩,
     ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,
       q.busLock,q.tf,q.rf,q.repeatClear,q.msr⟩,
     ⟨feat _,feat _,feat _,feat _,feat _,feat _⟩,core⟩

theorem slot_replay [inst : Bindings] (cpu : Schedule.Input s)
    (h : ReturnReady s) (pc : s.RIP = 0x207159)
    (u : Uart.Bus) (im : CodeImage u.ram)
    (tables : Frame BootPT.area s.external.ram u.ram) :
    X86.Machine.step {s with external := u} =
      some (.next {leave s with external := u}) := by
  let t := {s with external := u}
  have a : IRQ.Armed t := slot_arm cpu u s.traceEventsRev tables
  have enc : Encoded t.RIP [0x48,0x0f,0x07] := pc.symm ▸ encoded_sysret
  have ready : ReturnReady t :=
    ⟨h.cr0,h.cr4,h.lma,h.sce,h.star,h.kernel,h.cs,h.ss,h.low⟩
  exact sysret_step a ready (enc.fetch im) enc.low

theorem uniform_sysret (cpu : @Schedule.Input (bindAt e a) (input e a))
    (h : ReturnReady (input e a)) (pc : a.cpu.RIP = 0x207159) :
    InterruptReplay.Uniform e a (leave (input e a)) := by
  letI : Bindings := bindAt e a
  have actual : BusStep e a (leave (input e a)) := slot_sysret cpu h pc
  apply InterruptReplay.leaveUniform actual rfl
  intro m st fr
  let u : Uart.Bus := ⟨m,st,[],[]⟩
  exact ⟨{leave (input e a) with external := u},
    slot_replay cpu h pc u (cpu.code.frame (fr.mono fun _ hi => .inl (.inl hi)))
      (fr.mono fun _ ht => .inl (.inr (.inl ht))),rfl,rfl⟩

end Kernel.Proofs.Direct.SysTransition
