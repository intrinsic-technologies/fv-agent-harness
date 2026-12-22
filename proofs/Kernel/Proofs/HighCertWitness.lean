import Kernel.Proofs.HighCertService
import Kernel.Proofs.DmaRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c d : PlatformState} {o r : StepObs} {x : View} {op : Form} {pc : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {p : Addr} {v : UInt8}

structure Witness (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Nat)
    (b c : PlatformState) (o : StepObs) (x : View) (pc : Addr) (op : Form) : Prop where
  ready : Ready w e b
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  site : Origin D J x pc op
  ip : x.pc = pc
  same : Matches D x (view b)
  guard : op.guard x
  bus : ∃ t, Issued J e (raiseSignal (sig i) b) t (op.eval x (reading e sig op i b)) ∧
    Served w e (raiseSignal (sig i) b) t c o

inductive Trace (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {i : Nat} {b c : PlatformState} {o : StepObs} {x : View} {pc : Addr} {op : Form} : Witness D J w e sig i b c o x pc op → Trace D J w e sig i b c o
  | enter {i : Nat} {b d c : PlatformState} {o r : StepObs} : Ready w e b → Nmi.LiveRoundTrip w e sig i b d c o r →
      Trace D J w e sig i b d o
  | leave {i : Nat} {b d c : PlatformState} {o r : StepObs} : Ready w e b → Nmi.LiveRoundTrip w e sig i b d c o r →
      Trace D J w e sig (i+1) d c r

theorem ordinary (h : Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Origin D J x pc op) (ip : x.pc = pc) (same : Matches D x (view b))
    (g : op.guard x) :
    ∃ c o, Witness D J w e sig i b c o x pc op ∧ Ready w e c ∧ Resume.Carries sig i b c := by
  have ha := h.raise (sig i)
  have rel : Matches D x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact same
  obtain ⟨t,issued⟩ := site.issue (e := e) (ha.cpuInput clear) ha.backed ha.cpu.vmx ip rel g
  rw [(raised_fields (sig i) b).2.1] at issued
  have svc := issued.service ha
  refine ⟨_,_,⟨h,clear,site,ip,same,g,t,issued,svc⟩,issued.ready ha svc,?_⟩
  intro pending
  exact Eq.trans (congrArg (·.Current_Event) (issued.fixed svc)).symm pending

namespace Trace

variable (h : Trace D J w e sig i b c o)
include h

theorem edge : Edge e sig i b c o := by
  cases h with
  | issue step => obtain ⟨_,_,svc⟩ := step.bus; exact svc.exactStep
  | enter _ trip => exact trip.trip.enter
  | leave _ trip => exact trip.trip.leave

theorem quiet : CpuNicQuiet o ∧ o.uartWrites = [] := by
  cases h with
  | issue step => obtain ⟨_,_,svc⟩ := step.bus; exact ⟨svc.quiet,svc.uart⟩
  | enter _ trip => exact ⟨trip.enter.quiet,trip.enter.uart⟩
  | leave _ trip => exact ⟨trip.leave.quiet,trip.leave.uart⟩

theorem staging : Console.StagingStep e (raiseSignal (sig i) b) c o := by
  cases h with
  | issue step => obtain ⟨_,_,svc⟩ := step.bus; exact svc.staging
  | enter hb trip =>
    have ha := hb.raise (sig i)
    exact .ofUniform hb.cpu.world ha.dma ha.bar trip.uniformEnter trip.enter.exactStep
  | @leave k a d c u r ha trip =>
    have hb := ha.raise (sig k)
    have cfg := (raised_fields (sig (k+1)) b).1
    exact .ofUniform ha.cpu.world (by rw [cfg,trip.enter.cfg,hb.dma])
      (by rw [cfg,trip.enter.cfg,hb.bar]) trip.uniformLeave trip.leave.exactStep

theorem journal (mem : (p,v) ∈ storesAt e (raiseSignal (sig i) b))
    (low : ¬ Workspace p) (scratch : ¬ NmiFrameBytes awsInterruptProfile p) : J p v := by
  cases h with
  | issue step =>
    obtain ⟨_,issued,_⟩ := step.bus
    exact issued.journal mem low
  | enter _ trip =>
    have hf := trip.trip.delivery.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem)
    obtain ⟨j,hj,hp⟩ := List.mem_map.mp hf
    have bound := List.mem_range.mp hj
    change BitVec.ofNat 64 (0x1208fd8 + j) = p at hp
    exfalso
    apply scratch
    rw [← hp,InterruptFrame.inside,addr_nat (by omega)]
    omega
  | leave _ trip =>
    rw [trip.trip.restore.stores] at mem
    exact (List.not_mem_nil mem).elim

end Trace

def Held (D : Addr → Prop) (p : Addr) := Dma p ∧ D p

def Policy (e : PlatformEnv) (sig : SignalSchedule) (K : Check)
    (D : Addr → Prop) (I : Resume.Post) : Prop :=
  ∀ {i b c o}, I i b → K i b c o → I (i+1) c ∧
    ∀ {m}, retiredMemory e (raiseSignal (sig i) b) = some m → Frame (Held D) m c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Policy.none {K : Check} : Policy e sig K (fun _ => False) (fun _ _ => True) :=
  fun _ _ => ⟨trivial,fun _ _ hp => hp.2.elim⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Support.frame {m m' : Ram} (hw : valid w) (fr : Frame (Resume.StableByte w) m m')
    (dma : Frame (Held D) m m') : Frame (Support D) m m' := by
  intro p hp
  by_cases hold : Held D p
  · exact dma p hold
  · exact fr p (hp.stable hw fun hd hx => hold ⟨hd,hx⟩)

end Kernel.Proofs.Direct.HighCert
