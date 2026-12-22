import Kernel.Proofs.UserRunAvailable
import Kernel.Proofs.UserRunClassify
import Kernel.Proofs.UserInstrInt1

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure Transition (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) (i : Fin 16)
    (d : PlatformState) (o : StepObs) : Prop extends Advance w e sig k c i d o where
  retirement : ∃ t, Retired w e sig k c i t ∧ (d,o) = complete e (raiseSignal (sig k) c) t
  carries : Resume.Carries sig k c d
  route : Destination w e sig b k c i d ∨ ∃ z r, RunNmi.UserRoundTrip i w e sig k c d z o r

structure Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) (i : Fin 16) : Prop where
  checked : Checked w e sig b k c i
  outcome : UserGap e (raiseSignal (sig k) c) ∨ ∃ d o, Transition w e sig b k c i d o

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c d : PlatformState} {i : Fin 16} {o : StepObs}

theorem Step.retired (h : Step w e sig b k c i) (edge : Edge e sig k c d o) :
    Transition w e sig b k c i d o := by
  rcases h.outcome with gap | ⟨_,_,post⟩
  · exact (gap.not_retires ⟨_,_,edge⟩).elim
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (post.edge.symm.trans edge)
  exact post

theorem Step.advance (h : Step w e sig b k c i)
    (resume : ∀ d o, Transition w e sig b k c i d o → I w e sig b (k+1) d) :
    UserGap e (raiseSignal (sig k) c) ∨
      ∃ d o, Edge e sig k c d o ∧ RunEdge w e sig k c d o ∧ RunControl d ∧ I w e sig b (k+1) d := by
  rcases h.outcome with gap | ⟨d,o,post⟩
  · exact .inl gap
  · exact .inr ⟨d,o,post.edge,post.run,post.control,resume d o post⟩

theorem AtUser.step (src : AtUser w sig k i c)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (decode : CanFetch e (raiseSignal (sig k) c) →
      @UserInstr.PathReplay (bindAt e (raiseSignal (sig k) c)) i
        (fetchInput (input e (raiseSignal (sig k) c)))) : Step w e sig b k c i := by
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  have available := userAvailable src p (fun pass => (decode pass).strong)
  refine ⟨available.checked,?_⟩
  rcases available.outcome with gap | ⟨d,o,post⟩
  · exact .inl gap
  obtain ⟨_,t,r,eq⟩ := available.retired post.edge
  have state : d = (complete e (raiseSignal (sig k) c) t).1 := congrArg Prod.fst eq
  refine .inr ⟨d,o,post,⟨t,r,eq⟩,?_,?_⟩
  · rw [state]
    exact src.ready.toSource.carries p.boot.2.1 decode r.step
  · rcases post.next with free | trip
    · left
      rw [state] at free ⊢
      exact r.destination p src decode free
    · exact .inr trip

end Kernel.Proofs.Direct.UserRun
