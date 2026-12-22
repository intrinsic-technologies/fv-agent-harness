import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.SlotModelMxcsr
import Kernel.Proofs.UserRunSource
import Kernel.Proofs.UserStateRegion

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.SysTransition
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {a b c : PlatformState} {i : Fin 16} {x : View} {f : Addr} {o : StepObs}
variable {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem memoryStable (hw : valid w) (h : UserRun.UserMemory m)
    (hf : Frame (Resume.StableByte w) m n) (back : InterruptFrame.Backed n) :
    UserRun.UserMemory n := by
  have safe (p : Addr) (outside : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
      ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
    fun hit => outside (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)
  refine ⟨h.holes.frame (hf.mono fun _ => UserAccess.hole.stable hw),
    h.installed.frame (hf.mono ?_),h.trap.frame (hf.mono ?_),back,
    fun j => (h.slots j).frame (hf.mono ?_)⟩
  · intro p hp
    have area := UserFault.visible_protected (i := 0) (.inr (.inr hp))
    refine ⟨?_,safe p (area.off_nic hw)⟩
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
    rw [InterruptFrame.inside]
    omega
  · intro p hp
    refine ⟨?_,safe p (UserRun.trap_off_nic hw hp)⟩
    change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at hp
    rw [InterruptFrame.inside]
    omega
  · intro p hp
    refine ⟨?_,safe p (fun hit => RunSecurity.nic_outside_slot hw hit _ hp)⟩
    have := UserState.slot_high hp
    rw [InterruptFrame.inside]
    omega

inductive ReturnStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : Addr) : Check
  | pause {k : Nat} {b c : PlatformState} {o : StepObs} : KernelInterruption w e sig k b c o → ReturnStep w e sig i f k b c o
  | sysret {k : Nat} {b : PlatformState} : Ready w e b → ReturnAt w e (raiseSignal (sig k) b) i f →
      ReturnStep w e sig i f k b (resumed e (raiseSignal (sig k) b))
        (observed e (raiseSignal (sig k) b))

namespace ReturnStep
variable (s : ReturnStep w e sig i f k b c o)
include s

theorem live : Live.Tracked w e sig k b c o := by
  cases s with
  | pause p => exact p.live
  | sysret _ q => exact q.tracked

theorem priv : b.cpu.CPL = 0 := by
  cases s with
  | pause p => exact p.priv.1
  | sysret h _ => exact h.core.priv

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  cases s with
  | pause p => exact p.root
  | sysret _ _ => exact (Kept.raise b (sig k)).root

theorem mxcsr : c.cpu.MXCSR = b.cpu.MXCSR := by
  cases s with
  | pause p => exact p.mxcsr
  | sysret _ _ => exact raised_mxcsr b (sig k)

theorem modelReplay : BootPair.ModelReplay w e sig k b := by
  cases s with
  | pause p => exact p.modelReplay
  | sysret _ q => exact q.modelReplay

theorem replays : MacLog.Replays e (raiseSignal (sig k) b) := by
  cases s with
  | pause p => exact p.replays
  | sysret _ q => exact .unchanged q.bus rfl
end ReturnStep

structure Returned (w : InitialWorld) (b : PlatformState) (i : Fin 16)
    (x : View) (f : Addr) (c : PlatformState) : Prop where
  source : UserRun.Source i c
  ss : c.cpu.SS = returnSS
  data : DataKept b c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  pc : c.cpu.RIP = x.regs[1]
  regs : c.cpu.GPR = x.regs
  flags : c.cpu.RFLAGS = returnFlags (sanitize f)
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  code : Immutable c.cpu.external
  present : Present c.cpu.external
  precise : Service.Precise w c

theorem returnSource (q : ReturnAt w e a i f) (ha : Ready w e a) (state : KernelState a)
    (mem : UserRun.UserMemory a.cpu.external)
    (off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0) :
    UserRun.Source i (resumed e a) := by
  have frame : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
      a.cpu.external (resumed e a).cpu.external := q.serviced.frame
  have memory := memoryStable ha.world mem (frame.mono fun _ hp => hp.2)
    (ha.backed.service ha.world frame)
  have flags : (resumed e a).cpu.RFLAGS = returnFlags (sanitize f) :=
    leave_flags (s := input e a) q.flags
  refine ⟨q.slot,memory,post_roles q.ready,state.data.transfer rfl rfl rfl rfl,rfl,rfl,
    ha.event,ha.run.sti,ha.free,?_,?_,ha.aet,ha.run.taskSwitch,ha.run.breakpoint,
    ha.run.busLock,ha.run.msr,off,canonical_user q.target⟩
  · rw [flags]; exact returned_clear f (by decide)
  · rw [flags]; exact returned_clear f (by decide)

theorem returned (q : ReturnAt w e (raiseSignal (sig k) a) i f)
    (ha : Ready w e a) (state : KernelState a)
    (mem : UserRun.UserMemory b.cpu.external) (data : DataKept b a)
    (mx : a.cpu.MXCSR = b.cpu.MXCSR)
    (off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (hf : Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    (mt : Matches x (view a)) :
    Returned w b i x f (resumed e (raiseSignal (sig k) a)) := by
  let y := raiseSignal (sig k) a
  have hy := ha.raise (sig k)
  have atY : Frame (Resume.StableByte w) b.cpu.external y.cpu.external := by
    rw [show y.cpu.external = a.cpu.external from (raised_fields (sig k) a).2.2.2.2.1]
    exact hf
  have memY := memoryStable ha.world mem atY hy.backed
  have dataY : DataKept b y := data.trans (.raise a _)
  have offY : y.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [dataY.debugctl]; exact off
  have frame : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
      y.cpu.external (resumed e y).cpu.external := q.serviced.frame
  have regs : y.cpu.GPR = x.regs :=
    (congrArg View.regs (view_raise (sig k) a)).trans mt.regs
  exact ⟨returnSource q hy (state.raise _) memY offY,rfl,
    dataY.trans ⟨rfl,rfl,rfl,rfl,rfl⟩,(raised_mxcsr a (sig k)).trans mx,
    congrArg (·[1]) regs,regs,
    leave_flags (s := input e y) q.flags,atY.trans (frame.mono fun _ hp => hp.2),
    Nmi.liveImmutable ha.world hy.code frame,Nmi.livePresent ha.world hy.present frame,
    q.serviced.precise⟩

theorem KernelState.returnPlan (state : KernelState b) (he : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (system : UserState.System b.cpu) (image : UserState.Image b.cpu.external)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i) (memory : UserRun.UserMemory b.cpu.external)
    (off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0) (v : ReturnView x f)
    (mt : Matches x (view b)) :
    Resume.PlanCost e sig (ReturnStep w e sig i f) 1 k b (fun _ c => Returned w b i x f c) := by
  have text : inText b.cpu.RIP := by
    rw [show b.cpu.RIP = 0x207159 from mt.pc.trans v.pc]
    exact encoded_sysret.1
  apply afterPausesKernel (kernelHandler he) h state text (fun _ _ _ _ _ p => .pause p)
  intro j a _ path ha sa kept data m hf clear
  have mx := path.fold (fun _ t => t.cpu.MXCSR = b.cpu.MXCSR) rfl
    (fun _ _ _ _ eq _ p => p.mxcsr.trans eq)
  have pt : Frame BootPT.area b.cpu.external a.cpu.external :=
    m.mem.mono fun _ hp => Direct.Inputs.tables hp
  have q := sa.returnAt ha clear (system.transfer kept.regs) (ha.image image pt)
    (kept.root.trans root) v (mt.trans m)
  exact ⟨_,_,q.serviced.exactStep,.sysret ha q,
    returned q ha sa memory data mx off hf (mt.trans m),fun p => p⟩

end Kernel.Proofs.Direct.SlotModel
