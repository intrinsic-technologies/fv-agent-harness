import Kernel.Proofs.AssemblySlice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

namespace Slice
open X86 X86Proofs Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall PidVisit PidPending)
open SlotModel.Schedule (owner current Visit VisitStep successor change_to_user)
open Direct.Schedule (procTF)

variable {j l t m n : Nat} {c d z : PlatformState} {ip entry sp : Addr} {o : StepObs}

variable {S : Invariant} {cost : Nat}

structure Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  run : RunEdge w e sig k x y o
  replay : BootPair.ModelReplay w e sig k x

abbrev History (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) :=
  Span e sig (Checked w e sig) 0 b k (traceWith e sig b k)

theorem History.read (h : History w e sig b l) (lt : k < l) :
    let s := traceWith e sig b
    CoveredPrefix e sig b (k+1) ∧ Edge e sig k (s k) (s (k+1)) (obsWith e sig b k) ∧
      Checked w e sig k (s k) (s (k+1)) (obsWith e sig b k) := by
  have path := h.map (Q := fun j u v r => Edge e sig j u v r ∧ Checked w e sig j u v r)
    (fun _ _ _ _ edge ch => ⟨edge,ch⟩)
  have tr := path.traced (b₀ := b) rfl covered_zero
  exact ⟨tr.1.mono lt,tr.2.2 k (Nat.zero_le _) lt⟩

theorem History.extendUser (h : History w e sig b i)
    (span : Span e sig (UserRun.UserEdge w e sig b 0) i (traceWith e sig b i) j
      (traceWith e sig b j)) : History w e sig b j :=
  h.trans (span.map (fun _ _ _ _ _ ch => ⟨ch.run,ch.replay⟩))

omit [Kernel.Proofs.NetworkConfig] in
theorem earlier (span : Span e sig P i a j x) : i ≤ j :=
  span.fold (fun l _ => i ≤ l) (Nat.le_refl _)
    (fun _ _ _ _ le _ _ => Nat.le_succ_of_le le)

theorem fromStartup (hb : Booted pin w e b) (start : Startup S w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) :
    let s := traceWith e sig b
    Here w e sig b i (s i) ∧ Chosen S w e sig b i (s i) ∧ History w e sig b i ∧
      ∀ k, k ≤ i → ExecutionInvariant w e sig b k (s k) := by
  obtain ⟨path,out⟩ := start.arrival first
  have history : History w e sig b i :=
    path.map (fun _ _ _ _ _ t => ⟨t.step,t.replay⟩)
  have run := path.map (Q := RunEdge w e sig) (fun _ _ _ _ _ t => t.step)
  have cfg := run.fold (fun _ z => z.nic.cfg = b.nic.cfg) rfl
    (fun _ _ _ _ prev edge _ => edge.timing.2.2.1.trans prev)
  have fr := run.fold (fun _ z => Frame (Fixed w) b.cpu.external z.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ tick => prev.trans tick.frame)
  have active : Active w e sig b i (traceWith e sig b i) := .stop (.user out.1)
  refine ⟨⟨hb,(run.traced (b₀ := b) rfl covered_zero).1,rfl,⟨run,active⟩,
    ⟨fr,out.control.text,out.control.masked⟩,cfg⟩,out,history,?_⟩
  intro k le
  rcases Nat.lt_or_eq_of_le le with hi | rfl
  · have pending : ∀ t, 0 ≤ t → t ≤ k → ¬ Chosen S w e sig b t (traceWith e sig b t) :=
      fun t _ lo u => first.2 t (Nat.lt_of_le_of_lt lo hi) u.1.cpu.ready.slot.user.cpl
    have pre := start.traceThrough (b₀ := b) rfl covered_zero (Nat.zero_le k)
      (fun t lo lt _ => pending t lo (Nat.le_of_lt lt))
    have seg : Segment w e sig b 0 b (Chosen S w e sig b) :=
      ⟨start,fun u => ⟨u.control,.user u.1⟩⟩
    exact ⟨pre.2.1.map (fun _ _ _ _ _ t => t.step),
      .inr (.during seg ⟨rfl,Nat.zero_le _,pending⟩ rfl)⟩
  · exact ⟨run,.inr active⟩

theorem Result.traced (r : Result w e sig b j n ip entry sp cost l y)
    (cov : CoveredPrefix e sig b (j+1)) :
    let s := traceWith e sig b
    ∃ k t, j+1+cost ≤ k ∧ k+83 ≤ t ∧ t+157 ≤ l ∧ CoveredPrefix e sig b l ∧ s l = y ∧
      SlotModel.Schedule.Changed w e 0 0 (s k) (s t) ∧
      Returned w e sig b j n ip entry sp k (s k) l y ∧
      y.cpu.CPL = 3 ∧ c6iMetalLayout.activeSlotOfCR3 y.cpu.CR3 = some 1 ∧
      interruptFlag y.cpu = 0 := by
  obtain ⟨k,x,lo,_,pre,_,out⟩ := r
  obtain ⟨covered,atK,_⟩ := pre.traced (b₀ := b) rfl cov
  subst x
  obtain ⟨t,sw,rest,done,eq,change,_⟩ := out.visit.traced rfl covered
  exact ⟨k,t,lo,sw,rest,done,eq,change,out,out.pending.active.slot.user.cpl,
    out.pending.active.slot.active,out.pending.active.masked⟩

end Slice
end Kernel.Proofs.Direct.Assembly
