import Kernel.Proofs.ScheduleRunIretPost
import Kernel.Proofs.ScheduleRunIretTrap
import Kernel.Proofs.UserRunSource
import Kernel.Proofs.ScheduleRunNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b : PlatformState} {ip usp f : Addr} {x : View} {m : Ram} {i : Fin 16}

theorem AtIret.source (h : AtIret w e a ip usp (SysTransition.sanitize f))
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (sys : UserState.System a.cpu) (image : UserState.Image a.cpu.external)
    (mem : UserRun.UserMemory a.cpu.external) (data : UserInstr.Segments a.cpu)
    (dbg : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0) :
    UserRun.Source i (resumed e a ip usp (SysTransition.sanitize f)) := by
  have r := h.ready
  have q := r.run
  have fl := flags a.cpu.RFLAGS f r.vm
  exact ⟨h.slot root sys image,h.memory mem,post_roles _ _ _ _ _,post_segments data,
    rfl,rfl,r.event,q.sti,rfl,fl.2.1,fl.2.2,r.aet,q.taskSwitch,q.breakpoint,q.busLock,
    q.msr,dbg,SysTransition.canonical_user h.ret.low⟩

structure Entered (i : Fin 16) (x : View) (ip usp : Addr) (c : PlatformState) : Prop where
  source : UserRun.Source i c
  data : c.cpu.SS.is_64bit_mode_data_segment = some false
  nonCode : c.cpu.SS.is_code = some false
  ss : c.cpu.SS = RunNmi.uss
  pc : c.cpu.RIP = ip
  regs : c.cpu.GPR = Vector.set x.regs (gprIndex 4) usp
  frame : Frame Inputs x.ram c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Entered.control {c : PlatformState} (h : Entered i x ip usp c) : RunControl c :=
  ⟨by intro hz; rw [h.source.slot.user.cpl] at hz; contradiction,h.source.masked⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Entered.rax {c : PlatformState} (h : Entered i x ip usp c) : c.cpu.GPR[0] = x.regs[0] := by
  rw [h.regs]
  simp [gprIndex]

omit [Kernel.Proofs.NetworkConfig] in
theorem Entered.rsp {c : PlatformState} (h : Entered i x ip usp c) : c.cpu.GPR[4] = usp := by
  rw [h.regs]
  change (Vector.set x.regs 4 usp)[4] = usp
  rw [Vector.getElem_set_self]

structure DataExit (b c : PlatformState) : Prop where
  ds : c.cpu.DS = RunNmi.filtered b.cpu.DS
  es : c.cpu.ES = RunNmi.filtered b.cpu.ES
  fs : c.cpu.FS = RunNmi.based b.cpu.FS
  gs : c.cpu.GS = RunNmi.based b.cpu.GS
  descriptors : Frame Descriptors.Area b.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR

omit [Kernel.Proofs.NetworkConfig] in
theorem DataExit.before {c : PlatformState} (d : DataExit a c) (r : SlotModel.DataKept b a)
    (fr : Frame Descriptors.Area b.cpu.external a.cpu.external)
    (mx : a.cpu.MXCSR = b.cpu.MXCSR) : DataExit b c := by
  refine ⟨?_,?_,?_,?_,fr.trans d.descriptors,d.mxcsr.trans mx⟩
  · rw [d.ds,r.ds]
  · rw [d.es,r.es]
  · rw [d.fs,r.fs]
  · rw [d.gs,r.gs]

theorem handoff_exit (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : ExitState b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (sys : UserState.System b.cpu) (image : UserState.Image b.cpu.external)
    (mem : UserRun.UserMemory b.cpu.external)
    (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    ∃ c o, Edge e sig k b c o ∧ Control w e sig k b c o ∧ Entered i x ip usp c ∧
      DataExit b c ∧ MacLog.Replays e (raiseSignal (sig k) b) ∧ Resume.Carries sig k b c := by
  let a := raiseSignal (sig k) b
  have h := AtIret.of_exit env ready state clear p mt stack low
  have keep := SlotModel.Kept.raise b (sig k)
  have ram : a.cpu.external = b.cpu.external := (raised_fields (sig k) b).2.2.2.2.1
  have off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by
    unfold a
    rcases sig k with _ | (_ | _) <;> exact dbg
  have src := h.source (keep.root.trans root) (sys.transfer keep.regs)
    (ram.symm ▸ image) (mem.raise (sig k)) (state.raise (sig k)).data off
  have registers : a.cpu.GPR = x.regs := (congrArg View.regs (view_raise (sig k) b)).trans mt.regs
  refine ⟨_,_,h.serviced.exactStep,h.control ready,⟨src,rfl,rfl,rfl,rfl,?_,?_⟩,
    DataExit.before (a := a) ⟨rfl,rfl,rfl,rfl,
      (h.serviced.region ready.world).mono fun _ hp => .inr (.inl hp),rfl⟩
      (SlotModel.DataKept.raise b (sig k)) (by rw [ram]; exact .refl _) (raise_mxcsr b (sig k)),
    .unchanged h.bus rfl,fun pending => pending⟩
  · exact congrArg (fun rs : Regs => Vector.set rs (gprIndex 4) usp) registers
  · have after : Frame Inputs a.cpu.external (resumed e a ip usp (SysTransition.sanitize f)).cpu.external :=
      (h.serviced.region ready.world).mono fun _ hp => .inl (.inr (.inr hp))
    rw [ram] at after
    exact mt.mem.trans after

theorem handoff (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (sys : UserState.System b.cpu) (image : UserState.Image b.cpu.external)
    (mem : UserRun.UserMemory b.cpu.external)
    (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    ∃ c o, Edge e sig k b c o ∧ Control w e sig k b c o ∧ Entered i x ip usp c ∧
      DataExit b c ∧ MacLog.Replays e (raiseSignal (sig k) b) ∧ Resume.Carries sig k b c :=
  handoff_exit env ready (.kernel state) clear root sys image mem dbg p mt stack low

end Kernel.Proofs.Direct.Schedule.UserReturn
