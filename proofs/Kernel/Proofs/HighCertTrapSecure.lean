import Kernel.Proofs.HighCertTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {o : StepObs} {x : View} {op : Form} {pc : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {p : Addr} {v : UInt8}

structure TrapWitness (D : Addr → Prop) (J : Addr → UInt8 → Prop)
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

inductive TrapSecure (D : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {i : Nat} {b c : PlatformState} {o : StepObs} {x : View} {pc : Addr} {op : Form} : TrapWitness D J w e sig i b c o x pc op →
      Live.Tracked w e sig i b c o → TrapSecure D J w e sig i b c o
  | pause {i : Nat} {b c : PlatformState} {o : StepObs} : Trap.Interruption w e sig i b c o → TrapSecure D J w e sig i b c o

theorem trapOrdinary (h : Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Origin D J x pc op) (ip : x.pc = pc) (same : Matches D x (view b)) (g : op.guard x) :
    ∃ c o, TrapWitness D J w e sig i b c o x pc op ∧ Ready w e c ∧ Resume.Carries sig i b c := by
  have ha := h.raise (sig i)
  have rel : Matches D x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact same
  obtain ⟨t,issued⟩ := site.issue (e := e) (ha.cpuInput clear) ha.aperture ha.vmx ip rel g
  rw [(raised_fields (sig i) b).2.1] at issued
  have svc := issued.service ha
  refine ⟨_,_,⟨h,clear,site,ip,same,g,t,issued,svc⟩,issued.ready ha svc,?_⟩
  intro pending
  exact Eq.trans (congrArg (·.Current_Event) (issued.fixed svc)).symm pending

namespace TrapWitness
variable (h : TrapWitness D J w e sig i b c o x pc op)
include h

theorem live (safe : Protects w J) (pub : PublicAt w D x op) :
    Live.Tracked w e sig i b c o := by
  obtain ⟨t,issued,svc⟩ := h.bus
  have a := h.ready.raise (sig i)
  have same : Matches D x (view (raiseSignal (sig i) b)) := by rw [view_raise]; exact h.same
  have keep := issued.protectedFrame a.world safe a.dma a.bar svc
  rw [(raised_fields (sig i) b).2.2.2.2.1] at keep
  refine ⟨svc.safe,h.site.privateStep a.world safe pub (a.cpuInput h.clear) a.aperture a.vmx
    h.ip same h.guard a.dma a.bar svc.exactStep,svc.noMmio,svc.quiet,svc.uart,
    keep,svc.precise,svc.cfg.trans (congrArg NicState.cfg (raised_fields (sig i) b).1),?_⟩
  intro delivered
  have free := (issued.ready a svc).free
  rw [delivered.2] at free
  contradiction

theorem recorded : Journal J (op.eval x (reading e sig op i b)).write := by
  obtain ⟨_,issue,_⟩ := h.bus
  exact issue.recorded

theorem fixed : fixedPart c.cpu = fixedPart (raiseSignal (sig i) b).cpu := by
  obtain ⟨_,issue,svc⟩ := h.bus
  exact issue.fixed svc

theorem cacheEq : c.cpu.CS = b.cpu.CS ∧ c.cpu.SS = b.cpu.SS := by
  have eq := h.fixed
  rcases hs : sig i with _ | (_ | _) <;> rw [hs] at eq <;>
    exact ⟨congrArg (·.CS) eq,congrArg (·.SS) eq⟩

theorem segments (seg : Trap.Segments b) : Trap.Segments c :=
  seg.transfer h.cacheEq.1 h.cacheEq.2

theorem caches : Trap.Caches b c :=
  ⟨fun g => h.cacheEq.1.trans g,fun g => h.cacheEq.2.trans g,fun _ g => h.cacheEq.2.trans g⟩

theorem kept : Kept b c := by
  obtain ⟨_,issue,svc⟩ := h.bus
  exact (Kept.raise b (sig i)).trans (.ofFixed h.fixed (issue.tables h.ready.world svc))

theorem data : DataKept b c := (DataKept.raise b _).trans (.fixed h.fixed)

theorem descriptors : Frame Descriptors.Area b.cpu.external c.cpu.external := by
  obtain ⟨_,issue,svc⟩ := h.bus
  have fr := issue.descriptors h.ready.world svc
  rw [(raised_fields (sig i) b).2.2.2.2.1] at fr
  exact fr

theorem result {I : Resume.Post} (live : Live.Tracked w e sig i b c o)
    (policy : Policy e sig (TrapSecure D J w e sig) D I) (inv : I i b)
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    let y := (op.eval x (reading e sig op i b)).apply x
    I (i+1) c ∧ Matches D y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external := by
  obtain ⟨t,issued,svc⟩ := h.bus
  obtain ⟨post,service⟩ := policy inv (.issue h live)
  have stable : Frame (Resume.StableByte w) t.external.ram c.cpu.external :=
    svc.frame.mono (fun _ hp => hp.2)
  have hf := Direct.HighCert.Support.frame h.ready.world stable (service issued.uniform.1.ram)
  have eq := issued.ram
  rw [(raised_fields (sig i) b).2.2.2.2.1] at eq
  rw [eq] at stable hf
  exact ⟨post,⟨Eq.trans (congrArg (·.RIP) svc.cpu) issued.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issued.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) svc.cpu) issued.raw.flags,
    (Direct.HighCert.writeBoth h.same.mem _).trans hf⟩,(Direct.HighCert.writeBoth fr _).trans stable⟩

end TrapWitness

namespace TrapSecure
variable (h : TrapSecure D J w e sig i b c o)
include h

theorem edge : Edge e sig i b c o := by
  cases h with
  | issue t _ => obtain ⟨_,_,svc⟩ := t.bus; exact svc.exactStep
  | pause p =>
    cases p with
    | enter step => exact step.trip.enter
    | leave step => exact step.trip.leave

theorem live : Live.Tracked w e sig i b c o := by
  cases h with
  | issue _ l => exact l
  | pause p => exact p.live

theorem run : RunEdge w e sig i b c o := .live h.live

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := by
  cases h with
  | issue t _ =>
    obtain ⟨_,issued,_⟩ := t.bus
    exact MacLog.Replays.realizes issued.uniform.1 issued.raw
  | pause p => exact p.replays

theorem modelReplay (hm : restricted w b.cpu.external) : BootPair.ModelReplay w e sig i b := by
  cases h with
  | issue t _ =>
    exact t.site.modelReplay t.ready.toReady t.clear hm t.ready.root t.ready.aperture t.ip t.same t.guard
  | pause p => exact p.modelReplay

theorem retain (hm : restricted w b.cpu.external) : restricted w c.cpu.external :=
  hm.frame (h.live.frame.mono fun _ hp => .inr (.inr hp))

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
  cases h with
  | issue t _ =>
    exact ⟨t.ready.core.priv,Eq.trans (congrArg (·.CPL) t.fixed) (t.ready.raise (sig i)).core.priv⟩
  | pause p => exact p.priv

theorem kept : Kept b c := by
  cases h with
  | issue t _ => exact t.kept
  | pause p => exact trapKept p

theorem root : c.cpu.CR3 = b.cpu.CR3 := h.kept.root

theorem descriptors : Frame Descriptors.Area b.cpu.external c.cpu.external := by
  cases h with
  | issue t _ => exact t.descriptors
  | pause p => exact trapDescriptors p

theorem journal (mem : (p,v) ∈ storesAt e (raiseSignal (sig i) b))
    (low : ¬ Workspace p) (scratch : ¬ NmiFrameBytes awsInterruptProfile p) : J p v := by
  cases h with
  | issue t _ =>
    obtain ⟨_,issued,_⟩ := t.bus
    exact issued.journal mem low
  | pause step => exact (scratch (trapStores step p v mem)).elim

theorem present : Backing b.cpu.external c.cpu.external := replayPresent h.edge h.replays

theorem dma : (raiseSignal (sig i) b).nic.cfg.dma = c6iMetalLayout.nicDma := by
  rw [(raised_fields (sig i) b).1]
  cases h with
  | issue t _ => exact t.ready.dma
  | pause p =>
    cases p with
    | enter step => exact step.before.dma
    | leave step => rw [step.trip.enter.timing.2.2.1,step.before.dma]

end TrapSecure
end Kernel.Proofs.Direct.SlotModel.HighCert
