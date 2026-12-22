import Kernel.Proofs.NicAdminMacStore
import Kernel.Proofs.PrefixPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac.Copy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry NicExec EgressRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k n : Nat}
  {a b c b₀ : PlatformState} {u : Fin 6} {o : StepObs} {R : Resume.Post}

def Logged (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) : Check :=
  fun k x y o => PC.protect (Quiet w e sig) k x y o ∧
    (SafeJournal (storesAt e (raiseSignal (sig k) x)) ∨
      (MacLog.Checks w e sig b₀ k ∧ ∃ m, CopyPhase w e sig b₀ (k+1) m))

theorem Logged.guarded (h : PC.protect (Guarded w e sig) k a c o) :
    Logged w e sig b₀ k a c o :=
  ⟨⟨h.1.1,h.2⟩,.inl h.1.2⟩

theorem Storing.logged (h : Storing w e sig u i b k a c o)
    (phase : CopyPhase w e sig b₀ i u.val) (hw : valid w)
    (atI : traceWith e sig b₀ i = b) (idle : FlowCert.AdminIdle b.nic.dev) :
    Logged w e sig b₀ k a c o := by
  refine ⟨h.1,h.2.imp_right ?_⟩
  intro done
  obtain ⟨_,_,post,checks⟩ := done.advance phase hw atI idle
  obtain ⟨l,_,_,eq,path,_⟩ := done.last
  have lo := path.fold (fun t _ => i ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  exact ⟨checks k (by omega) (Nat.lt_succ_self _),_,post⟩

theorem Logged.next (h : Logged w e sig b₀ k a c o) (step : Edge e sig k a c o)
    (phase : CopyPhase w e sig b₀ k n) (hw : valid w)
    (atK : traceWith e sig b₀ k = a) (idle : FlowCert.AdminIdle a.nic.dev) :
    MacLog.Checks w e sig b₀ k ∧ ∃ m, CopyPhase w e sig b₀ (k+1) m := by
  rcases h.2 with safe | done
  · have path : Span e sig (PC.protect (Guarded w e sig)) k a (k+1) c :=
      .snoc (.zero _ _) step ⟨⟨h.1.1,safe⟩,h.1.2⟩
    obtain ⟨_,_,post,checks⟩ := guardedPhase phase hw atK idle path
    exact ⟨checks k (Nat.le_refl _) (Nat.lt_succ_self _),_,post⟩
  · exact done

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) : Check :=
  fun k x y o => PC.protect (Quiet w e sig) k x y o ∧ MacLog.Checks w e sig b₀ k

end Kernel.Proofs.Direct.NicAdmin.Mac.Copy
