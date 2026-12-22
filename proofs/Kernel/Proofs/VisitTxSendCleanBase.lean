import Kernel.Proofs.VisitTxSendTables
import Kernel.Proofs.DmaRunInactive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.SlotModel.StackOnly.HighCert (NoRxBooked)
open Direct.DmaRun (KernelData adminView)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr} {o : StepObs}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {R S : Resume.Post}

def Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (R : Resume.Post) (i : Nat) (a : PlatformState) : Prop :=
  PhysicalPlan VisitInvariant w e sig b (fun k c => Span e sig KernelData i a k c ∧ R k c) i a

theorem Plan.weaken (path : Plan w e sig b R i a) (f : ∀ {l y}, R l y → S l y) :
    Plan w e sig b S i a := by
  obtain ⟨m,pos,run⟩ := path
  exact ⟨m,pos,run.weaken fun out => ⟨out.1,f out.2⟩⟩

theorem Plan.after (path : Plan w e sig b R i a)
    (f : ∀ {l y}, R l y → Plan w e sig b S l y) : Plan w e sig b S i a := by
  unfold Plan at path ⊢
  refine path.after ?_
  rintro l y ⟨pre,out⟩
  obtain ⟨m,pos,run⟩ := f out
  exact ⟨m,pos,run.weaken fun post => ⟨pre.trans post.1,post.2⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem silent (priv : a.cpu.CPL = 0) (empty : o.mmioWrites = []) :
    KernelData k a c o := by
  refine ⟨priv,?_⟩
  rw [empty]
  intro _ hit
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem cpuData (cpu : RunService.GuardedCpu w e sig k a c o) :
    KernelData k a c o := silent cpu.priv cpu.empty

theorem leafData (hw : valid w) (path : Span e sig (RxLeaf w e sig) i a k c) :
    Span e sig KernelData i a k c :=
  path.map fun _ _ _ _ _ s => cpuData (rxLeafProgress hw s).guarded

theorem bookedData (path : Span e sig (NoRxBooked D J w e sig) i a k c) :
    Span e sig KernelData i a k c :=
  path.map fun _ _ _ _ _ s => silent s.1.1.trace.priv.1 s.1.1.trace.trace.quiet.1.2.2

theorem postedData {p h v : Nat} {x z : PlatformState} {f : ByteArray}
    (out : Published w e sig b j p h x f k a v z) :
    Span e sig KernelData k a v z := by
  obtain ⟨m,d,o,rfl,bell,_⟩ := out.issued
  have door := doorAt bell
  refine Span.snoc (bell.prior.map fun _ _ _ _ _ s => silent s.silent.1 s.silent.2.2)
    bell.edge ⟨door.kernel.priv.1,?_⟩
  rw [door.event]
  intro event hit
  obtain rfl := List.mem_singleton.mp hit
  exact .inl rfl

theorem issuedView (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (queue : QueueCut e sig b j (traceWith e sig b j))
    (up : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b j)) :
    adminView (traceWith e sig b (j+1)).nic.dev = adminView (traceWith e sig b j).nic.dev := by
  have hb := ent.here.boot
  obtain ⟨_,_,rank,managed⟩ := queue up
  obtain ⟨t,ret,_⟩ := ent.tr.retirement
  have events : (obsWith e sig b j).mmioWrites = [] := by
    rw [(next_trace (b₀ := b) (sig := sig) (k := j) ret.step.retire).2.1]
    exact UserRun.mmio_empty hb.1 managed.armed.events ret.writes
  let u := steppedWith e sig b j
  have eq : u.nic = (traceWith e sig b j).nic := (raised_fields _ _).1
  rw [DmaRun.events_at ret.step] at events
  rw [(next_trace (b₀ := b) (sig := sig) (k := j) ret.step.retire).1,← eq]
  exact DmaRun.inactive (cfg := u.nic.cfg) (d := u.nic.dev) (m := t.external.ram)
    (e.nicInput u.stepNum) (e.rxFrames u.stepNum) (DmaRun.config hb sig j).1
    (by rw [eq,rank.idle.history.read]) (by rw [eq,rank.idle.history.groups])
    (by rw [eq,rank.idle.empty]) (by rw [eq,events]; intro _ hit; contradiction)

def Good (x : PlatformState) : Prop :=
  x.nic.dev.adminHead = 11 ∧ x.nic.dev.ctrl.failed = false

theorem through (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (queue : QueueCut e sig b j (traceWith e sig b j))
    (clean : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b j) → Good (traceWith e sig b j))
    (path : Span e sig KernelData (j+1) (traceWith e sig b (j+1)) k c)
    (old : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b j)) : Good c := by
  obtain ⟨_,_,_,managed⟩ := queue old
  obtain ⟨_,ret,_⟩ := ent.tr.retirement
  have next := managed.retire ent.here.boot ret
  have same := (next.idle.through ent.here.boot rfl call.covered path).2.trans
    (issuedView ent queue old)
  exact ⟨(congrArg Ena.Device.adminHead same).trans (clean old).1,
    (congrArg (fun dev => dev.ctrl.failed) same).trans (clean old).2⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
