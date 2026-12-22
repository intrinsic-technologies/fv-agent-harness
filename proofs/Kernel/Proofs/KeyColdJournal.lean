import Kernel.Proofs.ConsoleRunEdge
import Kernel.Proofs.NicExecResponse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

def Clean (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c _ => ¬ Resume.Delivered a c →
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) →
      awsInterruptProfile.nmiStack.contains p →
      KernelLinkMap.pinned.isPrivateIst2ScrubPc a.cpu.RIP ∧
        NmiFrameBytes awsInterruptProfile p ∧ v = 0

def Journals (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (n : Nat) : Prop :=
  ∀ k < n, Clean e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i j k n : Nat} {o : StepObs} {R : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem Clean.offStack
    (away : ¬ Resume.Delivered a c → ∀ {p v}, (p,v) ∈ storesAt e (raiseSignal (sig i) a) →
      ¬ awsInterruptProfile.nmiStack.contains p) : Clean e sig i a c o :=
  fun ordinary _ _ hit stack => (away ordinary hit stack).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem Clean.workspace
    (dest : ¬ Resume.Delivered a c → ∀ {p v}, (p,v) ∈ storesAt e (raiseSignal (sig i) a) →
      Workspace p) : Clean e sig i a c o := by
  apply Clean.offStack
  intro ordinary p v hit
  have ws := dest ordinary hit
  change ¬ (0x1208000 ≤ p.toNat ∧ p.toNat < 0x1209000)
  unfold Workspace at ws
  omega

theorem Clean.cold (h : Nmi.Tracked w e sig i a c o) (edge : Edge e sig i a c o)
    (he : EnvValid c6iMetalLayout e) : Clean e sig i a c o := by
  cases h.replay with
  | issue proof =>
    obtain ⟨_,site,g⟩ := proof.site
    have issue := Verified.issue site.checked proof.boundary proof.clear site.bytes g
    obtain ⟨_,_,ret⟩ := issue.retire proof.boundary
    exact Clean.workspace (fun _ _ _ hit => ret.store hit)
  | enter ready ctx pending =>
    have bus := (Nmi.uniform_enter ready ctx pending).1
    have eq := (PlatformStepResult.next.inj (edge.symm.trans bus.retire)).1
    have actual : Resume.Delivered a c := by
      refine ⟨?_,?_⟩
      · rw [← (raised_fields (sig i) a).2.2.2.2.2.2.2.2.1]
        exact ready.free
      · rw [eq]
        rfl
    exact fun ordinary => (ordinary actual).elim
  | leave paused =>
    intro _ p v hit
    rw [InterruptReplay.leave_stores (Nmi.uniform_leave paused he).1 rfl] at hit
    cases hit

theorem Clean.quiet (h : NicExec.Quiet w e sig i a c o) : Clean e sig i a c o :=
  Clean.workspace fun ordinary _ _ hit => Console.quiet_dest h ordinary hit

theorem Clean.guarded (h : NicExec.Guarded w e sig i a c o) : Clean e sig i a c o :=
  Clean.quiet h.1

theorem Clean.bar (h : NicBar.Checked w e sig i a c o) : Clean e sig i a c o := by
  rcases h with irq | ⟨_,off,src,store⟩
  · exact Clean.quiet irq.quiet
  · obtain ⟨_,issue,_⟩ := store.bus
    apply Clean.offStack
    intro _ p v hit
    rw [store.stores] at hit
    obtain ⟨l,hl,rfl,_⟩ :=
      (BusMemory.entry_iff (NicBar.ptr off) p (src.value (view a)) v).mp hit
    have lo := issue.word.lo
    have hi := issue.word.hi
    change l < 4 at hl
    change ¬ (0x1208000 ≤ _ ∧ _ < 0x1209000)
    rw [addr_sum _ _ (by omega)]
    omega

theorem Clean.init (h : NicExec.InitCheck w e sig i a c o) : Clean e sig i a c o :=
  h.elim Clean.guarded Clean.bar

omit [Kernel.Proofs.NetworkConfig] in
theorem Journals.zero : Journals e sig b 0 :=
  fun _ lt => (Nat.not_lt_zero _ lt).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem Journals.step (h : Journals e sig b i) (atI : traceWith e sig b i = a)
    (edge : Edge e sig i a c o) (clean : Clean e sig i a c o) :
    Journals e sig b (i+1) ∧ traceWith e sig b (i+1) = c := by
  subst a
  obtain ⟨atC,out,_⟩ := next_trace (b₀ := b) (sig := sig) (k := i) edge
  refine ⟨?_,atC⟩
  intro k lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
  · exact h k before
  · rw [atC,out]
    exact clean

omit [Kernel.Proofs.NetworkConfig] in
theorem Journals.through (h : Journals e sig b i) (atI : traceWith e sig b i = a)
    (path : Span e sig R i a j d)
    (check : ∀ {k x y out}, R k x y out → Edge e sig k x y out → Clean e sig k x y out) :
    Journals e sig b j ∧ traceWith e sig b j = d :=
  path.fold (fun l z => Journals e sig b l ∧ traceWith e sig b l = z) ⟨h,atI⟩
    fun _ _ _ _ prev edge chk => prev.1.step prev.2 edge (check chk edge)

omit [Kernel.Proofs.NetworkConfig] in
theorem Journals.span (h : Journals e sig b i) (atI : traceWith e sig b i = a)
    (path : Span e sig R i a j d)
    (check : ∀ {k x y out}, R k x y out → Edge e sig k x y out → Clean e sig k x y out) :
    Journals e sig b j :=
  (h.through atI path check).1

omit [Kernel.Proofs.NetworkConfig] in
theorem Journals.plan {P : Resume.Post} (h : Journals e sig b i)
    (atI : traceWith e sig b i = a) (path : Resume.PlanCost e sig R n i a P)
    (check : ∀ {k x y out}, R k x y out → Edge e sig k x y out → Clean e sig k x y out) :
    Resume.PlanCost e sig R n i a (fun j d =>
      P j d ∧ Journals e sig b j ∧ traceWith e sig b j = d) := by
  apply path.history.weaken
  rintro _ _ ⟨span,_,post⟩
  exact ⟨post,h.through atI span check⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Journals.onTrace (h : Journals e sig b n) :
    ∀ k < n, ¬ Kernel.Proofs.Checked.NmiDeliveredAt e sig b k →
      ∀ p v, (p,v) ∈ storesAt e (steppedWith e sig b k) →
        awsInterruptProfile.nmiStack.contains p →
        KernelLinkMap.pinned.isPrivateIst2ScrubPc (traceWith e sig b k).cpu.RIP ∧
          NmiFrameBytes awsInterruptProfile p ∧ v = 0 :=
  h

end Kernel.Proofs.Direct.KeyHandoff
