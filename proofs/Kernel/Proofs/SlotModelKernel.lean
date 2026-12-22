import Kernel.Proofs.SlotModelReturn
import Kernel.Proofs.BootContinuationInterrupt
import Kernel.Proofs.MacLogJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

structure DataKept (b c : PlatformState) : Prop where
  ds : c.cpu.DS = b.cpu.DS
  es : c.cpu.ES = b.cpu.ES
  fs : c.cpu.FS = b.cpu.FS
  gs : c.cpu.GS = b.cpu.GS
  debugctl : c.cpu.IA32_DEBUGCTL = b.cpu.IA32_DEBUGCTL

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {op : Form} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem DataKept.refl (b : PlatformState) : DataKept b b :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataKept.raise (b : PlatformState) (s : Option AsyncSignal) : DataKept b (raiseSignal s b) := by
  rcases s with _ | (_ | _) <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataKept.trans (h : DataKept a b) (g : DataKept b c) : DataKept a c :=
  ⟨g.ds.trans h.ds,g.es.trans h.es,g.fs.trans h.fs,g.gs.trans h.gs,g.debugctl.trans h.debugctl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataKept.fixed (eq : fixedPart c.cpu = fixedPart b.cpu) : DataKept b c :=
  ⟨congrArg (·.DS) eq,congrArg (·.ES) eq,congrArg (·.FS) eq,congrArg (·.GS) eq,
    congrArg (·.IA32_DEBUGCTL) eq⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DataKept.segments (h : DataKept b c) (g : UserInstr.Segments b.cpu) : UserInstr.Segments c.cpu :=
  g.transfer h.ds h.es h.fs h.gs

omit [Kernel.Proofs.NetworkConfig] in
theorem stepCpu (edge : Edge e sig i b c o) (step : BusStep e (raiseSignal (sig i) b) t) :
    c.cpu = {t with external := c.cpu.external} := by
  obtain ⟨u,actual,rfl,_⟩ := retired_iff.mp edge
  rw [RunSecurity.bus_unique actual step]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem dataEnter (edge : Edge e sig i b d o)
    (prepared : let a := raiseSignal (sig i) b
                RunNmi.Prepared (bindAt e a) (input e a)) :
    d.cpu.CPL = 0 ∧ DataKept b d := by
  have eq := stepCpu edge (RunNmi.uniform_enter prepared).1
  refine ⟨congrArg (·.CPL) eq,(DataKept.raise b (sig i)).trans ?_⟩
  exact ⟨congrArg (·.DS) eq,congrArg (·.ES) eq,congrArg (·.FS) eq,congrArg (·.GS) eq,
    congrArg (·.IA32_DEBUGCTL) eq⟩

structure KernelPause (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop
    extends Pause w e sig i b d c o r where
  before : Ready w e b
  start : Segments b
  prepared : let a := raiseSignal (sig i) b
             RunNmi.Prepared (bindAt e a) (input e a)
  returning : let a := raiseSignal (sig (i+1)) d
              RunNmi.Returning (bindAt e a) b.cpu (input e a)

def KernelHandler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Prop :=
  ∀ {k a}, Ready w e a → Segments a → inText a.cpu.RIP → Resume.Eligible sig k a →
    ∃ d c o r, KernelPause w e sig k a d c o r

theorem KernelHandler.handler (h : KernelHandler w e sig) : Handler w e sig := by
  intro k a ready seg ip go
  obtain ⟨d,c,o,r,p⟩ := h ready seg ip go
  exact ⟨d,c,o,r,p.toPause⟩

namespace KernelPause
variable (p : KernelPause w e sig i b d c o r)
include p

theorem enterReplays : MacLog.Replays e (raiseSignal (sig i) b) :=
  .pushes (RunNmi.uniform_enter p.prepared).1 _ (RunNmi.enter_bus _ _)

theorem leaveReplays : MacLog.Replays e (raiseSignal (sig (i+1)) d) :=
  .unchanged p.returning.uniform.1 rfl

theorem mid : d.cpu.CPL = 0 :=
  (dataEnter p.trip.enter p.prepared).1

theorem returnCpu :
    c.cpu = {RunNmi.leave b.cpu (input e (raiseSignal (sig (i+1)) d)) with
      external := c.cpu.external} :=
  stepCpu p.trip.leave p.returning.uniform.1

theorem enterRoot : d.cpu.CR3 = b.cpu.CR3 :=
  Eq.trans (congrArg (·.CR3) (stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1))
    (Kept.raise b (sig i)).root

theorem leaveRoot : c.cpu.CR3 = d.cpu.CR3 :=
  Eq.trans (congrArg (·.CR3) p.returnCpu) (Kept.raise d (sig (i+1))).root

theorem cs : c.cpu.CS = kcs := congrArg (·.CS) p.returnCpu

theorem ss : c.cpu.SS = DescriptorRead.kss := congrArg (·.SS) p.returnCpu

theorem data : DataKept b c := by
  have eq := p.returnCpu
  refine ((dataEnter p.trip.enter p.prepared).2.trans (DataKept.raise d (sig (i+1)))).trans ?_
  exact ⟨congrArg (·.DS) eq,congrArg (·.ES) eq,congrArg (·.FS) eq,congrArg (·.GS) eq,
    congrArg (·.IA32_DEBUGCTL) eq⟩

theorem kernel (h : KernelState b) : KernelState c :=
  ⟨.inl p.cs,p.ss,p.data.segments h.data⟩
end KernelPause

inductive KernelInterruption (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check
  | enter {k a d c o r} : KernelPause w e sig k a d c o r → KernelInterruption w e sig k a d o
  | leave {k a d c o r} : KernelPause w e sig k a d c o r → KernelInterruption w e sig (k+1) d c r

theorem KernelPause.kernelDetour (p : KernelPause w e sig i b d c o r) :
    Resume.Detour e sig (KernelInterruption w e sig) i b (i+2) c :=
  p.trip.detour (.enter p) (.leave p)

namespace KernelInterruption
variable (h : KernelInterruption w e sig i b c o)
include h

theorem interruption : Interruption w e sig i b c o := by
  cases h with
  | enter p => exact .enter p.toPause
  | leave p => exact .leave p.toPause

theorem live : Live.Tracked w e sig i b c o := h.interruption.live

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  cases h with
  | enter p => exact p.enterRoot
  | leave p => exact p.leaveRoot

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
  cases h with
  | enter p => exact ⟨p.before.core.priv,p.mid⟩
  | leave p => exact ⟨p.mid,p.ready.core.priv⟩

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := by
  cases h with
  | enter p => exact p.enterReplays
  | leave p => exact p.leaveReplays

theorem modelReplay : BootPair.ModelReplay w e sig i b := by
  cases h with
  | enter p => exact p.prepared.modelReplay
  | leave p => exact p.returning.modelReplay

end KernelInterruption

theorem Retirement.fixed (h : Retirement w e sig i b c o op) :
    fixedPart c.cpu = fixedPart (raiseSignal (sig i) b).cpu := by
  obtain ⟨_,issue,svc⟩ := h.bus
  exact issue.fixed svc

theorem Retirement.data (h : Retirement w e sig i b c o op) : DataKept b c :=
  (DataKept.raise b (sig i)).trans (.fixed h.fixed)

theorem Retirement.kept (h : Retirement w e sig i b c o op) : Kept b c := by
  obtain ⟨_,bus,svc⟩ := h.bus
  exact (Kept.raise b _).trans (.ofFixed (bus.fixed svc) (bus.tables h.before.world svc))

theorem Retirement.priv (h : Retirement w e sig i b c o op) :
    b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  ⟨h.before.core.priv,Eq.trans (congrArg (·.CPL) h.fixed) (h.before.raise (sig i)).core.priv⟩

theorem Retirement.replays (h : Retirement w e sig i b c o op) :
    MacLog.Replays e (raiseSignal (sig i) b) := by
  obtain ⟨_,issue,_⟩ := h.bus
  exact .realizes issue.uniform.1 issue.raw

def KernelChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => KernelInterruption w e sig k a c o ∨ ∃ op, Retirement w e sig k a c o op

namespace KernelChecked
variable (h : KernelChecked w e sig i b c o)
include h

theorem checked : Checked w e sig i b c o :=
  h.imp_left fun p => p.interruption

theorem live : Live.Tracked w e sig i b c o := h.checked.live

theorem run : RunEdge w e sig i b c o := h.checked.run

theorem root : c.cpu.CR3 = b.cpu.CR3 :=
  h.elim KernelInterruption.root fun ⟨_,s⟩ => s.kept.root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  h.elim KernelInterruption.priv fun ⟨_,s⟩ => s.priv

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) :=
  h.elim KernelInterruption.replays fun ⟨_,s⟩ => s.replays

theorem modelReplay : BootPair.ModelReplay w e sig i b := by
  rcases h with pause | ⟨_,s⟩
  · exact pause.modelReplay
  · exact s.modelReplay
end KernelChecked

end Kernel.Proofs.Direct.SlotModel
