import Kernel.Proofs.RoleLoaderBudgetReject
import Kernel.Proofs.RunGuardHostBudget

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Budget
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold NetRun
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {n : Nat}
  {b x z : PlatformState} {i j : Nat}

def AtFeatures (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) : Prop :=
  ∃ p q m t r k c, Ramfs.Returned w e sig b p q m ∧ 62 ≤ t ∧ t+10+Paging.cost ≤ q ∧
    AdminPrefix w e sig b k c ∧ UserRun.TableFrame b c ∧
    NicExec.Admin.Start w e sig b t m.cpu.GPR r k c ∧ k ≤ n ∧
    Frame BudgetBytes b.cpu.external c.cpu.external

theorem armed (hb : Booted pin w e b) (h : HostArmed w e sig b i x j z)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) (le : j ≤ n) :
    Uncharged e sig b n (traceWith e sig b n) ∨ AtFeatures w e sig b n := by
  obtain ⟨cov,atJ,_⟩ := h.toHostPoll.ticks.traced (b₀ := b) rfl covered_zero
  obtain ⟨u,a,path,lo,l,d,reply,branch⟩ := KeyHandoff.before_user
    (commands hb h).toPrefix atJ cov (fun step => (Assembly.Tick.nicRead (b := b) step.1).kernel)
    le first.1
  rcases branch with ⟨_,failure⟩ | ⟨_,attrs⟩
  · exact .inl (down hb failure reply.tail (reply.budget hb h) first)
  obtain ⟨covU,atU,_⟩ := path.traced atJ cov
  obtain ⟨k,c,_,late,res⟩ := KeyHandoff.before_user (attrs.adoption hb).toPrefix
    atU covU (fun step => (Assembly.Tick.nicQuiet (b := b) step.1).kernel) lo first.1
  have initial := attrs.budget hb h reply
  rcases res with bad | good
  · exact .inl (rejected hb attrs bad initial first)
  obtain ⟨p,q,m,t,ret,low,high,pre,tables,call⟩ := start hb reply attrs good
  exact .inr ⟨p,q,m,t,_,k,c,ret,low,high,pre,tables,call,late,
    initial.trans (good.fixed.mono fun _ hp => BudgetBytes.nic hp hb.1)⟩

theorem toFeatures (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Uncharged e sig b n (traceWith e sig b n) ∨ AtFeatures w e sig b n := by
  obtain ⟨i,x,_,lo,reset⟩ := KeyHandoff.before_user (b := b)
    (BootPair.resetPlan hb sig).toPrefix rfl covered_zero (fun step => step.kernel)
    (Nat.zero_le n) first.1
  rcases reset.cases with ⟨_,_,go⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · obtain ⟨_,_,_,le,h⟩ := KeyHandoff.before_user (reset.armedTick hb go).toPrefix
      reset.state reset.covered (fun step => step.kernel) lo first.1
    exact armed hb h first le
  · obtain ⟨_,_,_,_,done⟩ := KeyHandoff.before_user (reset.offline hb report.pc).toPrefix
      reset.state reset.covered (fun step => step.kernel) lo first.1
    exact .inl (offline hb done first)

end Kernel.Proofs.Direct.RoleLoader.Budget
