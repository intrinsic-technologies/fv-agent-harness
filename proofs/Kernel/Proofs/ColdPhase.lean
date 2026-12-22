import Kernel.Proofs.PlanHistory
import Kernel.Proofs.Sampled
import Kernel.Proofs.RngScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ColdPhase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j k n cut : Nat} {Z : Resume.Post}

structure At (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (c : PlatformState) : Prop where
  reached : Reached w e sig b i c
  context : Nmi.ContextAt e c
  path : Span e sig (Nmi.Tracked w e sig) 0 b i c

abbrev Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (n i : Nat) (c : PlatformState) (Z : Resume.Post) :=
  Resume.PlanCost e sig (Nmi.Tracked w e sig) n i c (fun j d => At w e sig b j d ∧ Z j d)

theorem beginAt (hb : Booted pin w e b) : At w e sig b 0 b :=
  ⟨⟨Boundary.boot hb,rfl,covered_zero⟩,Nmi.Context.boot hb,.zero _ _⟩

theorem At.actual (a : At w e sig b i c) : Nmi.Path w e sig b i :=
  by unfold Nmi.Path; rw [a.reached.actual]; exact a.path

theorem At.timed (a : At w e sig b i c) (hb : Booted pin w e b) (le : k ≤ i) :
    (traceWith e sig b k).tsc = e.clock.sample k :=
  (Nmi.timed hb a.actual le).2

theorem At.follow (a : At w e sig b i c) (hb : Booted pin w e b)
    {x : View} {Q : View → Prop} (hx : Matches x (view c)) (proof : Cert n x Q) :
    Plan w e sig b n i c (fun j d => i+n ≤ j ∧ ∃ y, Q y ∧ Matches y (view d)) := by
  apply (proof.cost a.reached hx a.context (Nmi.trackedRules hb)).history.weaken
  rintro j d ⟨seg,lo,reach,ctx,rest⟩
  exact ⟨⟨reach,ctx,a.path.trans seg⟩,lo,rest⟩

def Exit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (n : Nat) (Z : Resume.Post) (j : Nat) :=
  n ≤ j ∧ Rng.Checked w e sig b j ∧ At w e sig b j (traceWith e sig b j) ∧
    Z j (traceWith e sig b j)

theorem exitAt (hb : Booted pin w e b)
    (ip : ∀ {j c}, Z j c → inText c.cpu.RIP)
    (a : At w e sig b j c) (lo : 0+n ≤ j) (out : Z j c) :
    Exit w e sig b n Z j := by
  have eq := a.reached.actual
  subst c
  exact ⟨by omega,Rng.checked hb a.path (ip out),a,out⟩

end Kernel.Proofs.Direct.ColdPhase
