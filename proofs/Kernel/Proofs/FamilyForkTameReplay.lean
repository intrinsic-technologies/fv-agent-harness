import Kernel.Proofs.FamilyVmMapLogged
import Kernel.Proofs.SysTransitionReadsDirect
import Kernel.Proofs.SysTransitionReadsMemory

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunSecurity (BusAgree replaceRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ServiceByte := (c6iMetalLayout.slotRange 0).contains

theorem offService {s : Fin 16} {p : Addr} (ne : s ≠ 0)
    (h : (c6iMetalLayout.slotRange s).contains p) : ¬ ServiceByte p := by
  intro hit
  have dj := c6iMetalLayout_valid.slotsPairwiseDisjoint s 0 ne
  unfold PhysRange.disjoint at dj
  unfold ServiceByte PhysRange.contains at hit
  unfold PhysRange.contains at h
  omega

def SlotLocal (op : Form) (x : View) : Prop :=
  ∀ m : Ram, Frame (fun p => ¬ ServiceByte p) x.ram m →
    op.guard x → op.guard {x with ram := m} ∧
      ∀ sample, op.eval {x with ram := m} sample = op.eval x sample

theorem SlotLocal.page {op : Form} {x : View} (h : SlotLocal op x) :
    SysTransition.PrivateLocal op x :=
  fun m fr => h m (fr.mono fun _ off priv => off (UserRun.private_slot priv))

theorem load64 (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 8 → ¬ ServiceByte (p + bump i)) :
    SlotLocal (Kernel.Proofs.Direct.HighCert.Form.load64 p rex r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.HighCert.Read x.ram (x.ea am (3+am.tail.length)) p 8 at g
  have rd : memLoad m p 64 = memLoad x.ram p 64 :=
    memLoad_congr fun i hi => congrArg (fun b : Option UInt8 => b.getD 0) (fr _ (off i hi))
  refine ⟨⟨g.mapping,fun i hi => (fr _ (off i hi)) ▸ g.present i hi⟩,fun _ => ?_⟩
  change Effect.mk _ (x.put (Direct.Form.operandReg rex r) (memLoad m p 64)) x.flags .none = _
  rw [rd]
  rfl

theorem store64 (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 8 → ¬ ServiceByte (p + bump i)) :
    SlotLocal (Kernel.Proofs.Direct.SlotModel.HighCert.Form.store64 p rex r am) x := by
  intro m fr g
  change Kernel.Proofs.Direct.SlotModel.HighCert.Store x.ram (x.ea am (3+am.tail.length)) p 8 at g
  exact ⟨⟨g.mapping,fun i hi => (fr _ (off i hi)) ▸ g.present i hi⟩,fun _ => rfl⟩

def Replay (e : PlatformEnv) (a : PlatformState) : Prop :=
  ∀ m : Ram, AgreeOutside ServiceByte m a.cpu.external →
    ∃ t u, BusStep e a t ∧ BusStep e (replaceRam a m) u ∧ BusAgree ServiceByte t u

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {o : StepObs} {D : Addr → Prop}
  {x : View} {pc : Addr} {op : Form} {t : BusCpu}

theorem Replay.uniform (h : InterruptReplay.Uniform e b t) : Replay e b := by
  intro m same
  have sep : ∀ p, InterruptReplay.Region p → ¬ ServiceByte p := by
    intro p low hit
    have := (UserState.slot_high (s := 0) hit).1
    have := low.low
    omega
  obtain ⟨u,step,rel⟩ := h.replay sep (RunSecurity.replacement same)
  exact ⟨t,u,h.1,step,rel.agree⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Replay.pause (p : HighCert.KernelPauseStep w e sig k b c o) :
    Replay e (raiseSignal (sig k) b) := by
  cases p.slot with
  | enter q => exact .uniform (RunNmi.uniform_enter q.prepared)
  | leave q => exact .uniform q.returning.uniform

theorem Replay.memory (ready : HighCert.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (site : HighCert.Site D pc op) (ip : x.pc = pc)
    (mt : Direct.HighCert.Matches D x (view b)) (g : op.guard x)
    (loc : ∀ y, SlotLocal op y) : Replay e (raiseSignal (sig k) b) := by
  intro m same
  have ha := ready.raise (sig k)
  letI : Bindings := bindAt e (raiseSignal (sig k) b)
  have cpu := ha.cpuInput clear
  rw [← view_raise (sig k) b] at mt
  obtain ⟨g0,_⟩ := site.stable mt g
  have fr : Frame (fun p => ¬ ServiceByte p) (raiseSignal (sig k) b).cpu.external m :=
    fun p hp => same p hp
  obtain ⟨g1,e1⟩ := loc _ m fr g0
  let s0 := input e (raiseSignal (sig k) b)
  let alt : Uart.Bus := ⟨m,e.uartStatus (raiseSignal (sig k) b).stepNum,[],[]⟩
  let s := {s0 with external := alt}
  have cpu' := HighCert.Input.alternate cpu alt (fr.mono fun _ hp hit => by
    have := (UserState.slot_high (s := 0) hit).1
    have := hp.low
    omega)
  have pc0 : s0.RIP = pc := mt.pc.trans ip
  have code0 : Encoded s0.RIP op.bytes := by rw [pc0]; exact site.bytes
  obtain ⟨allowed,t1,step1,book1,raw1⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s0 cpu ha.vmx code0 g0
  obtain ⟨_,u,step',book',raw'⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s cpu' ha.vmx code0 g1
  have e1' : ∀ smp, op.eval (project s) smp = op.eval (project s0) smp := e1
  rw [e1'] at raw'
  exact ⟨t1,u,step1,step',SysTransition.realizes_agree raw1 raw'
    (book1.trans book'.symm) allowed same rfl⟩

end Kernel.Proofs.Direct.SlotModel.ForkTame
