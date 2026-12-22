import Kernel.Proofs.BootPrefixCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 430000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {b₀ b d c : PlatformState}
variable {sig : SignalSchedule} {i n : Nat} {o : StepObs}

structure Tracked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b d : PlatformState) (o : StepObs) : Prop where
  cold : ColdEdge w e sig i b d o
  replay : BootPair.ReplayCheck w e (raiseSignal (sig i) b)
  returns : Resume.Delivered b d → ∃ c r, Resume.RoundTrip w e sig i b d c o r ∧
    ColdEdge w e sig (i+1) d c r ∧ BootPair.ReplayCheck w e (raiseSignal (sig (i+1)) d)

theorem Tracked.round (h : Tracked w e sig i b d o) (go : Resume.Delivered b d) :
    ∃ c r, Resume.RoundTrip w e sig i b d c o r := by
  obtain ⟨c,r,trip,_⟩ := h.returns go
  exact ⟨c,r,trip⟩

theorem trackedRules (hb : Booted pin w e b₀) :
    Rules w e sig b₀ (Tracked w e sig) (ContextAt e) := by
  have h := coldRules (sig := sig) hb
  constructor
  · intro i a z o ctx edge ord
    obtain ⟨q,ctx'⟩ := h.step ctx edge ord
    obtain ⟨_,_,_,rt,proof⟩ := ord
    exact ⟨⟨q,.issue proof,fun del => Bool.noConfusion (rt.post.free.symm.trans del.2)⟩,ctx'⟩
  · intro i a reach ctx ip go
    obtain ⟨d,c,o,r,hp,hc,xc,p,q,cons⟩ := h.handle reach ctx ip go
    obtain ⟨en,lv⟩ := BootPair.ReplayCheck.handler reach.hb ctx ip go hp.enter
    exact ⟨d,c,o,r,hp,hc,xc,⟨p,en,fun _ => ⟨_,_,hp,q,lv⟩⟩,
      ⟨q,lv,fun del => False.elim (hp.noNested.2 del)⟩,cons⟩

abbrev Path (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) :=
  Span e sig (Tracked w e sig) 0 b n (traceWith e sig b n)

theorem cold (path : Path w e sig b n) : ColdPath w e sig b n :=
  path.map fun _ _ _ _ _ t => t.cold

theorem atStep (path : Path w e sig b n) (lt : i < n) :
    Tracked w e sig i (traceWith e sig b i) (traceWith e sig b (i+1)) (obsWith e sig b i) :=
  (path.traced (b₀ := b) rfl covered_zero).2.2 i (Nat.zero_le _) lt

theorem subpath (path : Path w e sig b n) (le : i ≤ n) : Path w e sig b i := by
  have paired := path.map (Q := fun k a z obs => Edge e sig k a z obs ∧ Tracked w e sig k a z obs)
    (fun _ _ _ _ edge p => ⟨edge,p⟩)
  have f := (paired.traced (b₀ := b) rfl covered_zero).2.2
  induction i with
  | zero => exact .zero _ _
  | succ j ih =>
    obtain ⟨edge,h⟩ := f j (Nat.zero_le _) le
    exact .snoc (ih (by omega)) edge h

theorem actualReturn (path : Path w e sig b n) (lt : i < n)
    (go : Kernel.Proofs.Checked.NmiDeliveredAt e sig b i) :
    CoveredPrefix e sig b (i+2) ∧
    Resume.RoundTrip w e sig i (traceWith e sig b i) (traceWith e sig b (i+1))
      (traceWith e sig b (i+2)) (obsWith e sig b i) (obsWith e sig b (i+1)) := by
  obtain ⟨c,r,trip⟩ := (atStep path lt).round go
  have cov := (cold path).covered.mono lt
  obtain ⟨hc,eq,obs⟩ := trip.leave.actual (b₀ := b) rfl cov
  subst c; subst r
  exact ⟨hc,trip⟩

theorem timed (hb : Booted pin w e b) (path : Path w e sig b n) (le : i ≤ n) :
    (traceWith e sig b i).stepNum = i ∧ (traceWith e sig b i).tsc = e.clock.sample i := by
  have edges := path.map (Q := Edge e sig) (fun _ _ _ _ edge _ => edge)
  have f := (edges.traced (b₀ := b) rfl covered_zero).2.2
  induction i with
  | zero => exact ⟨(entry hb).step,(entry hb).ticks⟩
  | succ j ih =>
    obtain ⟨t,s⟩ := ih (by omega)
    exact (f j (Nat.zero_le _) le).clock t s

end Kernel.Proofs.Direct.Nmi
