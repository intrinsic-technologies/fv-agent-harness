import Kernel.Proofs.HighCertSlotReplay
import Kernel.Proofs.HighCertCopies
import Kernel.Proofs.MacLogJournal
import Kernel.Proofs.SlotModelPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

export Kernel.Proofs.Direct.HighCert (Policy Held Backing)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c d : PlatformState} {o r : StepObs} {x : View} {op : Form} {pc : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {p : Addr} {v : UInt8}

structure Pause (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop
    extends SlotModel.Pause w e sig i b d c o r where
  enterReplays : MacLog.Replays e (raiseSignal (sig i) b)
  leaveReplays : MacLog.Replays e (raiseSignal (sig (i+1)) d)

structure Witness (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Nat)
    (b c : PlatformState) (o : StepObs) (x : View) (pc : Addr) (op : Form) : Prop where
  ready : Ready w e b
  segments : Segments b
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  site : Origin D J x pc op
  ip : x.pc = pc
  same : Matches D x (view b)
  guard : op.guard x
  bus : ∃ t, Issued J e (raiseSignal (sig i) b) t (op.eval x (reading e sig op i b)) ∧
    Served w e (raiseSignal (sig i) b) t c o

inductive Trace (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {i : Nat} {b c : PlatformState} {o : StepObs} {x : View} {pc : Addr} {op : Form} :
      Witness D J w e sig i b c o x pc op → Trace D J w e sig i b c o
  | enter {i : Nat} {b d c : PlatformState} {o r : StepObs} : Ready w e b → Segments b →
      Pause w e sig i b d c o r → Trace D J w e sig i b d o
  | leave {i : Nat} {b d c : PlatformState} {o r : StepObs} : Ready w e b → Segments b →
      Pause w e sig i b d c o r → Trace D J w e sig (i+1) d c r

theorem ordinary (h : Ready w e b) (seg : Segments b)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) (site : Origin D J x pc op)
    (ip : x.pc = pc) (same : Matches D x (view b)) (g : op.guard x) :
    ∃ c o, Witness D J w e sig i b c o x pc op ∧ Ready w e c ∧ Segments c ∧
      Kept b c ∧ Resume.Carries sig i b c := by
  have ha := h.raise (sig i)
  have rel : Matches D x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact same
  obtain ⟨t,issued⟩ := site.issue (e := e) (ha.cpuInput clear) ha.aperture ha.vmx ip rel g
  rw [(raised_fields (sig i) b).2.1] at issued
  have svc := issued.service ha
  obtain ⟨kept,sc⟩ := issued.kept h.world (seg.raise (sig i)) svc
  refine ⟨_,_,⟨h,seg,clear,site,ip,same,g,t,issued,svc⟩,issued.ready ha svc,sc,
    (Kept.raise b _).trans kept,?_⟩
  intro pending
  exact Eq.trans (congrArg (·.Current_Event) (issued.fixed svc)).symm pending

omit [Kernel.Proofs.NetworkConfig] in
theorem replayBacking (xs : MacLog.Batch) (m : Ram) : Backing m (MacLog.replay m xs) := by
  induction xs generalizing m with
  | nil => exact fun _ hp => hp
  | cons item xs ih =>
    intro p hp
    apply ih (PhysicalMemory.write m item.1 item.2)
    rw [peek_write]
    split
    · rfl
    · exact hp

omit [Kernel.Proofs.NetworkConfig] in
theorem pauseRetired (replays : MacLog.Replays e (raiseSignal (sig i) b))
    (onlyFrame : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig i) b) →
      NmiFrameBytes awsInterruptProfile p) :
    ∃ m, retiredMemory e (raiseSignal (sig i) b) = some m ∧
      Frame (Held D) b.cpu.external m := by
  obtain ⟨m,ret,eq⟩ := replays
  refine ⟨m,ret,?_⟩
  intro p hp
  have absent : MacLog.select (storesAt e (raiseSignal (sig i) b)) p = [] := by
    apply MacLog.select.empty.mpr
    intro v mem
    have scratch := onlyFrame p v mem
    have dma := hp.1
    unfold Direct.HighCert.Dma at dma
    rw [InterruptFrame.inside] at scratch
    omega
  unfold MacLog.Journal at eq
  rw [eq,MacLog.read_replay,absent,(raised_fields (sig i) b).2.2.2.2.1]
  rfl

theorem Pause.saved (h : Pause w e sig i b d c o r) (p : Addr) (v : UInt8)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig i) b)) :
    NmiFrameBytes awsInterruptProfile p := by
  have hf := h.trip.delivery.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem)
  obtain ⟨j,hj,hp⟩ := List.mem_map.mp hf
  have bound := List.mem_range.mp hj
  change BitVec.ofNat 64 (0x1208fd8 + j) = p at hp
  rw [← hp,InterruptFrame.inside,addr_nat (by omega)]
  omega

namespace Trace
variable (h : Trace D J w e sig i b c o)
include h

theorem edge : Edge e sig i b c o := by
  cases h with
  | issue step => obtain ⟨_,_,svc⟩ := step.bus; exact svc.exactStep
  | enter _ _ trip => exact trip.trip.enter
  | leave _ _ trip => exact trip.trip.leave

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := by
  cases h with
  | issue step =>
    obtain ⟨_,issued,_⟩ := step.bus
    exact MacLog.Replays.realizes issued.uniform.1 issued.raw
  | enter _ _ trip => exact trip.enterReplays
  | leave _ _ trip => exact trip.leaveReplays

theorem quiet : CpuNicQuiet o ∧ o.uartWrites = [] := by
  cases h with
  | issue step => obtain ⟨_,_,svc⟩ := step.bus; exact ⟨svc.quiet,svc.uart⟩
  | enter _ _ trip => exact ⟨trip.enter.quiet,trip.enter.uart⟩
  | leave _ _ trip => exact ⟨trip.leave.quiet,trip.leave.uart⟩

theorem dma : (raiseSignal (sig i) b).nic.cfg.dma = c6iMetalLayout.nicDma := by
  rw [(raised_fields (sig i) b).1]
  cases h with
  | issue step => exact step.ready.dma
  | enter hb _ _ => exact hb.dma
  | leave hb _ trip => rw [trip.trip.enter.timing.2.2.1,hb.dma]

theorem journal (mem : (p,v) ∈ storesAt e (raiseSignal (sig i) b))
    (low : ¬ Workspace p) (scratch : ¬ NmiFrameBytes awsInterruptProfile p) : J p v := by
  cases h with
  | issue step =>
    obtain ⟨_,issued,_⟩ := step.bus
    exact issued.journal mem low
  | enter _ _ trip => exact (scratch (trip.saved p v mem)).elim
  | leave _ _ trip =>
    rw [trip.trip.restore.stores] at mem
    exact (List.not_mem_nil mem).elim

theorem present (pre : (peek b.cpu.external p).isSome) : (peek c.cpu.external p).isSome := by
  obtain ⟨m,ret,hm⟩ := h.replays
  obtain ⟨_,_,eq,_,_,_,journal,_⟩ := cpu_retirement h.edge
  rw [← journal,Option.some.inj (eq.symm.trans ret),Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none =>
    unfold MacLog.Journal at hm
    rw [hm,(raised_fields (sig i) b).2.2.2.2.1]
    exact replayBacking _ _ _ pre

end Trace

end Kernel.Proofs.Direct.SlotModel.HighCert
