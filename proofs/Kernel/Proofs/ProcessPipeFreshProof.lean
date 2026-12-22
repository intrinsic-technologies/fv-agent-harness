import Kernel.Proofs.ProcessPipeFreshSchedule
import Kernel.Proofs.ProcessPipeFreshBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {s : TraceStates} {k j u r m n z : Nat} {ip : Addr}
  {i : Slot} {p : Rings.Pipe} {wr : Bool} {P : Check} {Q : Resume.Post}

theorem FreshSpan.partialRun (span : FreshSpan s k i j u r m p wr) :
    AttemptPrefix s k i j j m p wr ∧
      ∀ t, j ≤ t → t < m → ∀ q v xs, Commit s k t q v xs → q = p := by
  refine ⟨⟨?_,?_⟩,fun t lo hi q v xs event => (span.only t lo hi q v xs event).1⟩
  · intro t jt tm v xs event
    obtain ⟨_,lo,hi⟩ := span.only t jt tm _ _ _ event
    exact span.prefixOfCall.origin t lo hi v xs event
  intro t jt tm v jv vm xs ys first second
  obtain ⟨_,ut,tr⟩ := span.only t jt tm _ _ _ first
  obtain ⟨_,uv,vr⟩ := span.only v jv vm _ _ _ second
  exact span.prefixOfCall.once t ut tr v uv vr xs ys first second

theorem freshWindow (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b r)
    (entry : AttemptEntry (traceWith e sig b) i j u p)
    (away : Away (traceWith e sig b) i j u)
    (front : FreshQuiet (traceWith e sig b) j u)
    (tail : FreshQuiet (traceWith e sig b) r m)
    (spec : AttemptContract w e sig (traceWith e sig b) k z i j u p wr (freshStack wr)
      0x200cae P Q)
    (lo : u ≤ r) (hi : r ≤ k+z)
    (path : Span e sig P u (traceWith e sig b u) r (traceWith e sig b r)) :
    FreshSpan (traceWith e sig b) k i j u r m p wr := by
  refine ⟨entry,spec.partialRun r lo hi path ?_,?_⟩
  · intro t jt tr user
    rcases Nat.lt_or_ge t u with before | inside
    · exact away t jt before user
    have step := freshStep sim cov rfl path inside tr
    have kernel := (spec.check _ _ _ _ step).control.1.priv.1
    exact absurd (kernel.symm.trans user.1) (by decide)
  intro t jt tm q v xs event
  rcases Nat.lt_or_ge t u with before | inside
  · exact (front.noCommit jt before event).elim
  rcases Nat.lt_or_ge t r with tr | after
  · exact ⟨spec.other r lo hi path t inside tr q v xs event,inside,tr⟩
  exact (tail.noCommit after tm event).elim

theorem strongFreshScalar (pair : FreshPairing)
    (attempts : ∀ {w e sig b k n}, Booted pin w e b → FirstUser (traceWith e sig b) k →
      CoveredPrefix e sig b (k+n) → ScalarAttempts w e sig b k n) : StrongFreshScalar := by
  intro w e sig b k j i n ip p wr l entry call first cov jl issue
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have num := freshNumber sim call issue
  rcases freshDispatch sim cov call jl num with
    ⟨u,ju,ul,front,route⟩ | ⟨pending,quiet⟩
  · have attempt := route.attempt entry call issue ju front
    have handler := route.handler entry call issue attempt front
    have away := route.away entry
    have bound : k+(l-k) = l := Nat.add_sub_of_le (Nat.le_trans issue.start (Nat.le_of_lt jl))
    have available := attempts (n := l-k) entry.here.boot first (by rw [bound]; exact cov)
    obtain ⟨P,Q,m,pos,path,spec⟩ := available i j u p wr (freshStack wr) 0x200cae
      (by omega) issue attempt handler
    have check : ∀ t a c o, P t a c o →
        SlotModel.SysTransition.CodeCheck (fun _ => False) (handlerStores w i wr) w e sig
          (SlotModel.SysTransition.TameKcR (i ≠ 0)
            (SlotModel.SysTransition.NonRow SlotModel.SysTransition.PhysKeep) e sig) t a c o := by
      intro t a c o hit
      have code := spec.check t a c o hit
      exact ⟨⟨code.control,code.check.1⟩,code.skip⟩
    have paired := freshPair pair route entry path check
    rcases freshUntil sim cov ul rfl paired
        (fun step => (spec.check _ _ _ _ step.1).control.1.priv.1) with
      ⟨r,lo,rl,body,returned⟩ | ⟨pending,body⟩
    · have ur : u < r := by omega
      have actual := body.map (Q := P) fun _ _ _ _ _ step => step.1
      have span {d : Nat} (tail : FreshQuiet (traceWith e sig b) r d) :
          FreshSpan (traceWith e sig b) k i j u r d p wr :=
        freshWindow sim (cov.mono rl) attempt away front tail spec (Nat.le_of_lt ur)
          (by omega) actual
      have output := spec.output _ _ returned
      obtain ⟨reply,reads⟩ := freshFinish route entry call num check body output
      rcases freshTailPeers sim entry call cov (freshEligible num) reply (by omega) rl reads
        with ⟨d,a,rd,dl,tail,peers,out⟩ | ⟨pending,tail⟩
      · have frame := freshAttemptFrame route entry call num output
        refine .inl ⟨u,r,d,a,ur,rd,dl,span tail,peers.full frame,?_⟩
        rcases out with ⟨block,park⟩ | ⟨done,ready,saved⟩
        · exact .inl ⟨block,park,spec.blocked r ur (by omega) actual returned block⟩
        exact .inr ⟨done,ready,saved,spec.result r l ur (by omega) actual returned done⟩
      exact .inr ⟨pending,(span tail).partialRun⟩
    have actual := body.map (Q := P) fun _ _ _ _ _ step => step.1
    have empty : FreshQuiet (traceWith e sig b) l l := fun _ lo hi => by omega
    have span := freshWindow sim cov attempt away front empty spec ul (by omega) actual
    exact .inr ⟨pending,span.partialRun⟩
  exact .inr ⟨pending,noEarlierAttempt quiet k i p wr,
    fun _ lo hi _ _ _ event => (quiet.noCommit lo hi event).elim⟩

end Kernel.Proofs.Direct.ProcessPipeCall
