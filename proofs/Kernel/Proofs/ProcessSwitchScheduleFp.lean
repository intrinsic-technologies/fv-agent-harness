import Kernel.Proofs.ProcessSwitchArrivalFp
import Kernel.Proofs.ProcessSwitchTrapChoiceFp
import Kernel.Proofs.ProcessSwitchPeer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open Assembly.Slice (PeerFrame)
open SlotModel.Schedule (stateWord)
open SlotModel.ProcessRun.Orphan (frame_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 790000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {k l j : Nat} {i v : Fin 16}

private theorem FpChoice.land (selection : FpChoice w e sig b i z k l)
    (user : (traceWith e sig b l).cpu.CPL = 3)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i) :
    ∃ v d c, k < d ∧ d < l ∧ traceWith e sig b d = c ∧ FpSelected i v z c ∧
      (FpArrival w e sig b v d c l ∨ (i ≠ v ∧ Restart w e sig b v d c l)) := by
  obtain ⟨t,y,u,ret,v,kt,tl,held,p,run,pick⟩ := selection
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨d,c,lo,hi,land,fp⟩ :=
      held.install p kernel (allowed.imp_right And.right) pick run tl user
    obtain ⟨_,atC,_⟩ := land.edges.traced (b₀ := b) rfl covered_zero
    refine ⟨v,d,c,by omega,hi,atC,fp,?_⟩
    rcases fpLanding land (Nat.le_of_lt hi) user with out | bad
    · exact .inl out
    refine .inr ⟨?_,restart land bad (Nat.le_of_lt hi) user⟩
    intro eq
    subst i
    obtain ⟨r,dr,rl,dead⟩ := rejected land (land.saved bad.1) bad.2 (Nat.le_of_lt hi) user
    exact dead (live r (by omega) (by omega))
  obtain ⟨q,a,d,c,lo,bound,hi,scan,word,point,fp⟩ :=
    held.trapInstall p allowed ctx pick run tl user
  refine ⟨v,d,c,by omega,hi,point.actual,fp,?_⟩
  have fr := (trapPreserved scan.boot.1 point).peer v
  have status := (scan.peers v ((frame_live (c := a) (.refl _) v).mpr (.inl word))).2.frame fr
  rcases fpTrapLanding point scan allowed (fr.state.trans word) status (Nat.le_of_lt hi) user
    with out | bad
  · exact .inl out
  refine .inr ⟨?_,trapRestart point scan allowed word bad (Nat.le_of_lt hi) user⟩
  intro eq
  subst i
  obtain ⟨r,dr,rl,dead⟩ := trapRejected point scan allowed word bad.1.mode bad.2
    (Nat.le_of_lt hi) user
  exact dead (live r (by omega) (by omega))

private def InMemory (i : Fin 16) (z x : PlatformState) : Prop :=
  SavedSimd i z x.cpu.external

private theorem FpHeld.untilUser (held : FpHeld i z x) (app : Approach w e sig b k x)
    (hi : k ≤ l) (stop : ProcessView.User (traceWith e sig b) l i)
    (away : ∀ t, k ≤ t → t < l → ¬ ProcessView.User (traceWith e sig b) t i)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i) :
    Simd z (traceWith e sig b l) ∨ PeerVisit e sig b (InMemory i z) k l := by
  suffices ∀ fuel : Nat, l < k + fuel →
      Simd z (traceWith e sig b l) ∨ PeerVisit e sig b (InMemory i z) k l from this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro limit
    obtain ⟨v,d,c,kd,dl,act,fp,out⟩ := (held.choose app hi stop.1 live).land stop.1 live
    rcases out with ⟨r,y,dr,rl,atY,cpu,fr,last⟩ | ⟨ne,r,y,dr,rl,scan,round,keep⟩
    · have visit : ProcessView.User (traceWith e sig b) r v := by
        unfold ProcessView.User
        rw [atY]
        exact ⟨cpu.ready.slot.user.cpl,cpu.ready.slot.active⟩
      by_cases same : i = v
      · subst v
        have eq := (Nat.eq_or_lt_of_le rl).resolve_right fun early =>
          away r (by omega) early visit
        left
        rw [← eq,atY]
        exact (fp.1 rfl).trans last
      have lt : r < l := by
        apply (Nat.eq_or_lt_of_le rl).resolve_left
        intro eq
        subst r
        exact same (Option.some.inj (stop.2.symm.trans visit.2))
      refine .inr ⟨r,by omega,lt,visit.1,?_⟩
      rw [atY]
      exact (fp.2 same).frame (fr i same).image
    have alive := live d (by omega) (by omega)
    rw [act] at alive
    have facts := scan.parkFacts (fun _ bad => nomatch bad)
    have old : FpHeld i z y := .inr ⟨fpEmptyOwner facts.clearOwner,
      (fp.2 ne).frame ((keep i ne alive).mono fun _ hp => .inl (.inr (.inl hp)))⟩
    have next : Approach w e sig b r y := ⟨none,_,facts,.inl (scanRound facts round)⟩
    rcases ih old next (Nat.le_of_lt rl) (fun t rt => away t (by omega))
      (fun t rt => live t (by omega)) (by omega) with done | ⟨t,rt,tl,user,mem⟩
    · exact .inl done
    exact .inr ⟨t,by omega,tl,user,mem⟩

theorem FpHeld.complete (held : FpHeld i z x)
    (cuts :
      ∀ {w e sig b i k v l}, KernelVisit w e sig b k v → i ≠ v → k < l →
        CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
        (∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i) →
        let s := traceWith e sig b
        ∃ t, k < t ∧ t ≤ l ∧ Approach w e sig b t (s t) ∧
          Frame (IssueBytes i) (s k).cpu.external (s t).cpu.external ∧
          Frame (UserState.Reads i) (s k).cpu.external (s t).cpu.external ∧
          Frame (FxState.Save.region i) (s k).cpu.external (s t).cpu.external ∧
          SlotModel.Schedule.owner (s t).cpu.external ≠ SlotModel.SysTransition.slotWord (some i))
    (boot : Booted pin w e b) (app : Approach w e sig b k x) (lo : j < k) (hi : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    Simd z (Kernel.Spec.Execution.traceWith e sig b l) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have checked := sim.covered.mp cov
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  rw [sim.state cov]
  have away (t : Nat) (jt : j < t) (tl : t < l) : ¬ ProcessView.User (traceWith e sig b) t i := by
    have miss := next.away t jt tl
    unfold ProcessView.User at miss
    rw [sim.state (cov.mono (Nat.le_of_lt tl))] at miss
    exact miss
  have live := nextLive boot cov next
  rcases held.untilUser app hi stop (fun t kt => away t (by omega))
    (fun t kt => live t (by omega)) with done | ⟨d,kd,dl,user,old⟩
  · exact done
  refine peerVisits (P := InMemory i z) boot checked dl user stop
    (fun t dt => away t (by omega)) old ?_ ?_
  · intro a c t r v pending src path ne
    exact SavedSimd.frame pending (PeerFrame.user src path ne).image
  intro t v dt tl ne entry pending
  have before : SavedSimd i z (traceWith e sig b t).cpu.external := by
    have keep := PeerFrame.user entry.1.src.user (.snoc (.zero _ _) entry.1.tr.edge entry.1.log) ne
    exact SavedSimd.frame pending (fun p hp => (keep.image p hp).symm)
  obtain ⟨r,tr,rl,start,_,_,fr,off⟩ := cuts entry ne tl checked stop.1
    (fun q tq => live q (by omega))
  have atStart : FpHeld i z (traceWith e sig b r) := .inr ⟨off,before.frame fr⟩
  rcases atStart.untilUser start rl stop (fun q rq => away q (by omega))
    (fun q rq => live q (by omega)) with done | ⟨s,rs,sl,usr,mem⟩
  · exact .inl done
  exact .inr ⟨s,by omega,sl,usr,mem⟩

end Kernel.Proofs.Direct.ProcessSwitch
