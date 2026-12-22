import Kernel.Proofs.LiveEffects
import Kernel.Proofs.LiveSample
import Kernel.Proofs.NicBarReplay
import Kernel.Proofs.NicBarSetup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LiveNic
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open NicBar (Backed At Issued Source Word ptr store)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i k : Nat} {a b c d : PlatformState} {o q : StepObs} {t : BusCpu}
variable {pc next base : Addr} {r : BitVec 5} {off : Nat} {src : Source} {m : Ram}

structure Ready (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  live : Live.Ready w e b
  root : b.cpu.CR3 = 0x1a00000
  boot : BootPT.Ready b.cpu.external
  slots : UcWalk.Slots b.cpu.external
  backed : Backed b.cpu.external

theorem Ready.raise (h : Ready w e b) (s : Option AsyncSignal) :
    Ready w e (raiseSignal s b) := by
  have f := raised_fields s b
  refine ⟨h.live.raise s, f.2.2.2.2.2.2.2.1.trans h.root, ?_, ?_, ?_⟩
  · rw [f.2.2.2.2.1]; exact h.boot
  · rw [f.2.2.2.2.1]; exact h.slots
  · rw [f.2.2.2.2.1]; exact h.backed

omit [Kernel.Proofs.NetworkConfig] in
theorem outside (hw : valid w) (p : Addr) (hp : Inputs p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe p
  unfold DeviceSafe
  unfold Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem cpuFrame (hw : valid w) (word : Word (ptr off)) (v : BitVec 32) :
    Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m (store m off v) := by
  intro p hp
  unfold store
  apply memStore_getElem?_of_ne
  intro i hi eq
  have lo := word.lo
  have bound := word.hi
  have loc : (ptr off).toNat + i = p.toNat := by
    rw [← addr_sum _ _ (by omega)]
    exact congrArg BitVec.toNat eq
  apply hp
  right
  rw [nic_addr hw]
  change 0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000
  omega

theorem Ready.transfer (h : Ready w e a) (fixed : fixedPart c.cpu = fixedPart a.cpu)
    (frame : Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) a.cpu.external c.cpu.external)
    (precise : Service.Precise w c) (cfg : c.nic.cfg = a.nic.cfg)
    (mem : Backed c.cpu.external) : Ready w e c := by
  have hw := h.live.cpu.world
  have inputs : Frame Inputs a.cpu.external c.cpu.external := frame.mono (outside hw)
  have tables : Frame BootPT.area a.cpu.external c.cpu.external :=
    inputs.mono fun _ hp => Inputs.tables hp
  have ctx : Nmi.ContextAt e c := by
    apply Nmi.Context.transfer (s := input e a) h.live.context fixed
    · exact frame.mono fun _ hp => Descriptors.Area.off_nic hp hw
    · exact (Nmi.Context.backed h.live.context).frame (frame.mono fun _ => InterruptFrame.off_nic hw)
  have old := h.live.cpu
  have cpu : CpuBoundary w e c := by
    have fi : interruptFlag c.cpu = interruptFlag a.cpu :=
      extractLsb'_rflags_of_fixedPart fixed 9 (by decide) (by decide) (by decide)
    refine ⟨hw,old.code.frame (frame.mono (im_disjoint hw)),?_,?_,?_,
      Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) fixed) old.aet,
      fi.trans old.masked,
      Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) fixed) old.free,
      Eq.trans (congrArg (·.VMX_Operation_Mode) fixed) old.vmx,?_⟩
    · intro p hp
      rw [inputs p hp]
      exact old.present p hp
    · intro tick
      exact EntryCore.transfer (inst := mkStepBindings e.staticBindings tick) (old.atTime tick) fixed tables
    · exact executionReady_of_fixedPart old.run
        (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) fixed)
    · rw [show c.cpu.Current_Event = a.cpu.Current_Event from congrArg (·.Current_Event) fixed]
      exact old.event
  exact ⟨⟨cpu,ctx,precise,by rw [cfg,h.live.dma],by rw [cfg,h.live.bar]⟩,
    Eq.trans (congrArg (·.CR3) fixed) h.root,h.boot.frame tables,h.slots.frame tables,mem⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bus (h : Issued w e a t next off src) :
    t.external.ram = store a.cpu.external off (src.value (view a)) ∧
    t.external.storesRev.reverse = BusMemory.entries (ptr off) (src.value (view a)) ∧
    t.external.writesRev = [] := by
  have eq := h.raw.bus.trans (UcWalk.bar_store _ (ptr off) (src.value (view a)) h.word.hi)
  rw [eq]
  refine ⟨rfl,?_,rfl⟩
  change ((_ : List (Addr × UInt8)).reverse ++ []).reverse = _
  rw [List.append_nil,List.reverse_reverse]

structure Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (off : Nat) (src : Source)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  before : Ready w e b
  cleared : ¬ Resume.Pending (raiseSignal (sig i) b)
  effect : Live.EffectStep w e sig i b c o
  issue : ∃ t, Issued w e (raiseSignal (sig i) b) t next off src
  frame : Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) b.cpu.external c.cpu.external
  after : Ready w e c

theorem finish (h : Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (issue : Issued w e (raiseSignal (sig i) b) t next off src) :
    Step w e sig next off src i b (complete e (raiseSignal (sig i) b) t).1
      (complete e (raiseSignal (sig i) b) t).2 := by
  let a := raiseSignal (sig i) b
  have raised : Ready w e a := h.raise (sig i)
  have hw := h.live.cpu.world
  have ram := (bus issue).1
  have pre : Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) a.cpu.external t.external.ram := by
    rw [ram]
    exact cpuFrame hw issue.word _
  have backed : Backed t.external.ram := by
    rw [ram]
    exact raised.backed.store _ _
  have coherent := (backed.tail b.nic.cfg).coherent
  have regs : fixedPart t = fixedPart a.cpu := issue.raw.fixed
  have ring : t.CPL = 0 := Eq.trans (congrArg (·.CPL) regs) raised.live.cpu.core.priv
  have free : t.Event_Blocked.NMI_BLOCKED = false :=
    Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) regs) raised.live.cpu.free
  have same : a.cpu.external = b.cpu.external := (raised_fields (sig i) b).2.2.2.2.1
  have fixed : Frame (Fixed w) b.cpu.external t.external.ram := by
    rw [← same]
    exact pre.mono (fixed_disjoint hw)
  have effect := Live.EffectStep.ofBusFree (sig := sig) (i := i)
    h.live issue.step (.inl ring) issue.privateStep fixed coherent free
  have service := device_frame_on issue.step.retire issue.step.ram raised.live.dma raised.live.bar
    (P := fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (fun _ hp => hp)
  have frame := pre.trans service
  have post := raised.transfer (c := (complete e a t).1) regs frame effect.precise rfl
    (Backed.service (t := t) backed e a)
  exact ⟨h,clear,effect,⟨t,issue⟩,same ▸ frame,post⟩

theorem execute (site : At pc next r base off src) (h : Ready w e b)
    (ip : b.cpu.RIP = pc) (reg : (view b).reg r = base)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) :
    ∃ c o, Step w e sig next off src i b c o := by
  have raised := h.raise (sig i)
  have eq := view_raise (sig i) b
  obtain ⟨t,issue⟩ := site.issue raised.live clear raised.root raised.boot raised.slots
    raised.backed ((congrArg View.pc eq).trans ip) (by rw [eq,reg])
  exact ⟨_,_,finish h clear issue⟩

open scoped Service
openEnaInternals

end Kernel.Proofs.Direct.LiveNic
