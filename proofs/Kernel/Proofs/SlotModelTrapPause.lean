import Kernel.Proofs.SlotModelTrapLive
import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.RunNmiSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Caches (b c : PlatformState) : Prop where
  cs : b.cpu.CS = kcs → c.cpu.CS = kcs
  ss : b.cpu.SS = DescriptorRead.kss → c.cpu.SS = DescriptorRead.kss
  null : ∀ old, b.cpu.SS = nullDataSegment old → c.cpu.SS = nullDataSegment old

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {op : Form} {z : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem Caches.refl (b : PlatformState) : Caches b b := ⟨id,id,fun _ => id⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Caches.trans (h : Caches a b) (g : Caches b c) : Caches a c :=
  ⟨fun x => g.cs (h.cs x),fun x => g.ss (h.ss x),fun old x => g.null old (h.null old x)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Segments.transfer (h : Segments b)
    (cs : c.cpu.CS = b.cpu.CS) (ss : c.cpu.SS = b.cpu.SS) : Segments c := by
  rcases h with seg | ⟨code,old,st⟩
  · exact .inl (seg.transfer cs ss)
  exact .inr ⟨cs.trans code,old,ss.trans st⟩

theorem Retirement.cacheEq (s : Retirement w e sig i b c o op) :
    c.cpu.CS = b.cpu.CS ∧ c.cpu.SS = b.cpu.SS := by
  have eq := s.fixed
  rcases hs : sig i with _ | (_ | _) <;> rw [hs] at eq <;>
    exact ⟨congrArg (·.CS) eq,congrArg (·.SS) eq⟩

theorem Retirement.caches (s : Retirement w e sig i b c o op) : Caches b c :=
  ⟨fun h => s.cacheEq.1.trans h,fun h => s.cacheEq.2.trans h,fun _ h => s.cacheEq.2.trans h⟩

theorem Retirement.segments (s : Retirement w e sig i b c o op) (h : Segments b) :
    Segments c := h.transfer s.cacheEq.1 s.cacheEq.2

theorem Retirement.data (s : Retirement w e sig i b c o op) : DataKept b c :=
  (DataKept.raise b _).trans (.fixed s.fixed)

theorem Retirement.priv (s : Retirement w e sig i b c o op) :
    b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  ⟨s.before.core.priv,Eq.trans (congrArg (·.CPL) s.fixed) (s.before.raise (sig i)).core.priv⟩

structure Pause (z : Bool) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d c : PlatformState) (o r : StepObs) : Prop
    extends RunNmi.KernelTrip z w e sig i b d c o r where
  before : Ready w e b
  start : Segments b
  ready : Ready w e c
  segments : Segments c
  caches : Caches b c

def Handler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Prop :=
  ∀ {k a}, Ready w e a → Segments a → inText a.cpu.RIP → Resume.Eligible sig k a →
    ∃ z d c o r, Pause z w e sig k a d c o r

theorem handler (he : EnvValid c6iMetalLayout e) : Handler w e sig := by
  intro k b h seg text go
  rcases seg with g | ⟨cs,old,ss⟩
  · obtain ⟨d,c,o,r,p⟩ := RunNmi.slotRoundTrip he h g text go
    refine ⟨false,d,c,o,r,p.toKernelTrip,h,.inl g,p.ready,.inl (.kernel p.cs p.ss),
      fun _ => p.cs,fun _ => p.ss,?_⟩
    intro old eq
    have valid := g.valid
    rw [eq] at valid
    change some false = some true at valid
    cases valid
  · obtain ⟨d,c,o,r,p⟩ := RunNmi.nullRoundTrip he h cs ss text go
    exact ⟨true,d,c,o,r,p.toKernelTrip,h,.inr ⟨cs,old,ss⟩,p.ready,.inr ⟨p.cs,old,p.ss.trans ss⟩,
      fun _ => p.cs,fun x => p.ss.trans x,fun _ x => p.ss.trans x⟩

inductive Interruption (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check
  | enter {z k a d c o r} : Pause z w e sig k a d c o r → Interruption w e sig k a d o
  | leave {z k a d c o r} : Pause z w e sig k a d c o r → Interruption w e sig (k+1) d c r

namespace Pause
variable (p : Pause z w e sig i b d c o r)
include p

theorem detour : Resume.Detour e sig (Interruption w e sig) i b (i+2) c :=
  p.trip.detour (.enter p) (.leave p)

theorem data : DataKept b c := ⟨p.ds,p.es,p.fs,p.gs,p.debugctl⟩

theorem kept : Kept b c := (Kept.resume p.before p.ready p.trip p.mx).1

theorem matchesView : Matches (view b) (view c) := by
  have m := (Kept.resume p.before p.ready p.trip p.mx).2
  exact ⟨m.pc,m.regs,m.flags,p.trip.restore.frame.mono fun _ => Inputs.stable p.before.world⟩

theorem backing (back : UserRun.TrapBacked b.cpu.external) :
    UserRun.TrapBacked c.cpu.external := by
  apply Present.trap
  intro addr hp
  rw [p.trip.restore.frame addr (Inputs.stable p.before.world hp)]
  exact Present.ofTrap p.before.present back addr hp

theorem mid : d.cpu.CPL = 0 := (dataEnter p.trip.enter p.prepared).1

theorem enterRoot : d.cpu.CR3 = b.cpu.CR3 :=
  Eq.trans (congrArg (·.CR3) p.enter.cpu) (Kept.raise b (sig i)).root

theorem leaveRoot : c.cpu.CR3 = d.cpu.CR3 := p.kept.root.trans p.enterRoot.symm

theorem leaveReplay : BootPair.ModelReplay w e sig (i+1) d := by
  cases z
  · exact RunNmi.Returning.modelReplay (prev := b.cpu) p.returning
  · exact RunNmi.ReturningNull.modelReplay (prev := b.cpu) p.returning
end Pause

namespace Interruption
variable (h : Interruption w e sig i b c o)
include h

theorem live : Live.Tracked w e sig i b c o := by
  cases h with
  | enter p => exact p.trackedEnter
  | leave p => exact p.trackedLeave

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
  | leave p => exact p.leaveReplay
end Interruption

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Interruption w e sig k a c o ∨ ∃ op, Retirement w e sig k a c o op

namespace Checked
variable (h : Checked w e sig i b c o)
include h

theorem live : Live.Tracked w e sig i b c o :=
  h.elim Interruption.live fun ⟨_,s⟩ => s.tracked

theorem run : RunEdge w e sig i b c o := RunEdge.live h.live

theorem root : c.cpu.CR3 = b.cpu.CR3 :=
  h.elim Interruption.root fun ⟨_,s⟩ => s.kept.root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 :=
  h.elim Interruption.priv fun ⟨_,s⟩ => s.priv

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) :=
  h.elim Interruption.replays fun ⟨_,s⟩ => s.replays

theorem modelReplay : BootPair.ModelReplay w e sig i b := by
  rcases h with pause | ⟨_,s⟩
  · exact pause.modelReplay
  · exact s.modelReplay
end Checked

end Kernel.Proofs.Direct.SlotModel.Trap
