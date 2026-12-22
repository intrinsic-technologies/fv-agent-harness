import Kernel.Proofs.KeyColdJournalLaunchScheduler
import Kernel.Proofs.KeyStageLaunch
import Kernel.Proofs.PrefixPlanBasic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i n : Nat}
  {P : Check} {R : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem before_user (plan : Resume.PrefixPlan e sig P i a R)
    (atI : traceWith e sig b i = a) (cov : CoveredPrefix e sig b i)
    (priv : ∀ {k x y o}, P k x y o → x.cpu.CPL = 0)
    (le : i ≤ n) (user : (traceWith e sig b n).cpu.CPL = 3) :
    ∃ j c, Span e sig P i a j c ∧ j ≤ n ∧ R j c := by
  have bound : ∀ {j c}, Span e sig P i a j c → j ≤ n := by
    intro j c path
    apply Nat.le_of_not_lt
    intro lt
    have kernel := priv ((path.traced atI cov).2.2 n le lt)
    rw [user] at kernel
    contradiction
  rcases plan (n+1) (Nat.le_succ_of_le le) with ⟨j,c,path,_,res⟩ | ⟨c,path⟩
  · exact ⟨j,c,path,bound path,res⟩
  · exact (Nat.not_succ_le_self n (bound path)).elim

theorem LaunchChecked.priv {o : StepObs} (h : LaunchChecked w e sig i a c o) : a.cpu.CPL = 0 :=
  h.1.elim (fun step => step.priv.1) (fun issue => issue.1.ready.core.priv)

structure Entry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) : Prop where
  returned : ∃ online ip sp, Registry.Returned w e sig b online ip sp
    (SysTransition.sanitize 2) n (traceWith e sig b n)
  firstState : Registry.FirstState (traceWith e sig b) n
  journals : Journals e sig b n

theorem Entry.first (h : Entry w e sig b n) : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n := by
  obtain ⟨_,_,_,done⟩ := h.returned
  exact done.launch.first

def RestoreCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun i a =>
  ∃ online ip sp, ForRestore w e sig b online ip sp i a ∧
    ip.toNat < 2^47 ∧ sp.toNat < 2^47 ∧ Registry.PC.Before (traceWith e sig b) i ∧
    Journals e sig b i

theorem RestoreCut.entry (h : RestoreCut w e sig b i a) (he : EnvValid c6iMetalLayout e)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Entry w e sig b n := by
  obtain ⟨online,ip,sp,⟨start,pc,r12,tf,rsp,rd,ctx,root,cur⟩,ipLow,spLow,prior,logs⟩ := h
  have plan := launch_plan start he pc r12 tf rsp rd ctx ipLow spLow root cur
  have le : i ≤ n := Nat.le_of_not_lt fun lt => start.prior n lt first.1
  obtain ⟨j,y,path,_,done⟩ := before_user plan.toPrefix start.state start.covered
    LaunchChecked.priv le first.1
  have atJ := done.launch.first.unique first
  subst j
  have atY := done.state
  subst y
  have original := path.map (Q := Registry.PC.protect (Registry.LaunchStep w e sig))
    fun _ _ _ _ _ step => step.original
  exact ⟨⟨online,ip,sp,done⟩,done.history (prior.through start.state start.covered original),
    logs.launch start.state original⟩

def Startup : Prop :=
  ∀ {w e b}, Booted pin w e b → ∀ sig,
    Resume.PrefixPlan e sig (fun _ x _ _ => x.cpu.CPL = 0) 0 b (RestoreCut w e sig b)

theorem Startup.entry (boot : Startup) (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Entry w e sig b n := by
  obtain ⟨_,_,_,_,cut⟩ := before_user (boot hb sig) (b := b) rfl covered_zero
    (fun h => h) (Nat.zero_le n) first.1
  exact cut.entry hb.2.1 first

end Kernel.Proofs.Direct.KeyHandoff
