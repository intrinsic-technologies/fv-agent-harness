import Kernel.Proofs.AssemblyDriver

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

variable {S : Invariant} {R : Resume.Post} {Q : Check}

def Chosen (S : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) : Resume.Post :=
  fun j c => User w e sig b j c 0 ∧ S w e sig b j c

abbrev Startup (S : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) :=
  Resume.PrefixPlan e sig (Tick w e sig b) 0 b (Chosen S w e sig b)

theorem Chosen.control (p : Chosen S w e sig b k x) : RunControl x := by
  refine ⟨?_,p.1.cpu.ready.masked⟩
  intro zero
  have h := zero.symm.trans p.1.cpu.ready.slot.user.cpl
  contradiction

theorem Chosen.finish (p : Chosen S w e sig b k x) :
    RunControl x ∧ Stop w e sig b k x ∧ S w e sig b k x :=
  ⟨p.control,.user p.1,p.2⟩

theorem Chosen.afterPaging (hb : Booted pin w e b) (out : RunCold.Exit w e sig b k)
    (le : i ≤ k) : ¬ Chosen S w e sig b i (traceWith e sig b i) := by
  intro u
  have path := out.1.2.2.1.actual
  have priv := (Nmi.cold (Nmi.subpath path le)).ring hb
  have bad := priv.symm.trans u.1.cpu.ready.slot.user.cpl
  contradiction

theorem Startup.move (p : Startup S w e sig b)
    (cur : Here w e sig b k x) (out : RunCold.Exit w e sig b k) :
    Move S w e sig b k x :=
  .prefix cur p (fun _ _ _ _ _ t => t) Chosen.finish rfl (Nat.zero_le _)
    (fun _ _ hi => Chosen.afterPaging cur.boot out hi)

theorem Startup.arrival (p : Startup S w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    Span e sig (Tick w e sig b) 0 b k (traceWith e sig b k) ∧
    Chosen S w e sig b k (traceWith e sig b k) := by
  obtain ⟨j,_,hi,done,_,span,edges⟩ := p.traceBound (b₀ := b) rfl covered_zero
    (Nat.zero_le (k+1))
  have le : j ≤ k := by
    apply Nat.le_of_not_gt
    intro greater
    have priv := (edges k (Nat.zero_le _) (by omega)).2.kernel
    have bad := priv.symm.trans first.1
    contradiction
  rcases done with eq | out
  · omega
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact (first.2 j lt out.1.cpu.ready.slot.user.cpl).elim
  · exact ⟨span,out⟩

end Kernel.Proofs.Direct.Assembly
