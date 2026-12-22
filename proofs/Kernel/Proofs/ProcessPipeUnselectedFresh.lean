import Kernel.Proofs.ProcessPipeCall
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessPipeUnselectedStrong
import Kernel.Proofs.ProcessPipeUnselectedDispatch
import Kernel.Proofs.ProcessPipeFreshBody
import Kernel.Proofs.ProcessPipeFreshSchedule

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem quietAcross {s : TraceStates} {k j u r l : Nat}
    (pre : FreshQuiet s j u)
    (body : ∀ t, u ≤ t → t < r → ∀ p wr xs, ¬ Commit s k t p wr xs)
    (post : FreshQuiet s r l) :
    ∀ t, j ≤ t → t < l → ∀ p wr xs, ¬ Commit s k t p wr xs := by
  intro t lo hi p wr xs event
  rcases Nat.lt_or_ge t u with before | after
  · exact pre.noCommit lo before event
  rcases Nat.lt_or_ge t r with inside | later
  · exact body t after inside p wr xs event
  exact post.noCommit later hi event

theorem strongUnselectedFresh [Kernel.Proofs.NetworkConfig] (plans : ScalarPlans) (pair : FreshPairing) :
    StrongUnselectedFresh := by
  intro w e sig b k j i n ip dir l entry call
  dsimp only
  intro start cov jl num unrelated
  have boot := entry.here.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have atJ := sim.state (cov.mono (Nat.le_of_lt jl))
  have kj : k ≤ j := Nat.le_of_not_lt fun bad => start.2 j bad (by
    rw [atJ]
    exact entry.src.user.cpu.ready.slot.user.cpl)
  have number : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar dir := by
    unfold nr at num
    rw [atJ] at num
    exact num
  rcases freshDispatch sim cov call jl number with ⟨u,ju,ul,pre,route⟩ | pending
  case inr =>
    exact .inr ⟨pending.1,fun _ lo hi _ _ _ event => pending.2.noCommit lo hi event⟩
  have other := unselectedDispatch entry atJ unrelated ju pre route
  have input := route.input entry call number
  obtain ⟨m,pos,body⟩ := plans (i := i) (wr := dir) (sp := freshStack dir) (ret := 0x200cae)
    boot.2.1 sim (cov.mono ul) rfl input.ready input.seg input.code input.source
  have check : ∀ v a c o, ScalarEdge w e sig (traceWith e sig b u) i dir v a c o →
      CodeCheck (fun _ => False) (handlerStores w i dir) w e sig
        (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig) v a c o :=
    fun _ _ _ _ edge => CodeCheck.dropRx edge.1
  have lifted := freshPair (wr := dir) pair route entry body check
  have quiet {r c} (hi : r ≤ l)
      (path : Span e sig (fun t a y o =>
        ScalarEdge w e sig (traceWith e sig b u) i dir t a y o ∧
        RunGuardCold.Fresh.Tick w e sig b t a y o) u (traceWith e sig b u) r c) :=
    scalarNoCommit (w := w) sim (ProcessLaunch.topology boot start) start kj
      (Nat.le_of_lt ju) (cov.mono hi) rfl other path (fun edge => edge.1)
  rcases freshUntil sim cov ul rfl lifted (fun step => (check _ _ _ _ step.1).control.1.priv.1)
      with ⟨r,lo,rl,path,out⟩ | pending
  case inr =>
    refine .inr ⟨pending.1,?_⟩
    intro t jt tl p wr xs event
    rcases Nat.lt_or_ge t u with before | after
    · exact pre.noCommit jt before event
    exact quiet (Nat.le_refl _) pending.2 t after tl p wr xs event
  have silent := quiet rl path
  obtain ⟨rp,blocked⟩ := freshFinish route entry call number check path out
  have frame := freshAttemptFrame (r := r) route entry call number out
  rcases freshTailPeers sim entry call cov (freshEligible number) rp (by omega) rl blocked with
    ⟨d,x,rd,dl,post,peers,result⟩ | ⟨stop,post⟩
  · refine .inl ⟨d,x,by omega,dl,quietAcross pre silent post,FreshReplyPeers.full peers frame,?_⟩
    rcases result with ⟨_,park⟩ | ⟨_,answer,waiting⟩
    · exact .inl park
    exact .inr ⟨_,r,answer,waiting⟩
  exact .inr ⟨stop,quietAcross pre silent post⟩

end Kernel.Proofs.Direct.ProcessPipeCall
