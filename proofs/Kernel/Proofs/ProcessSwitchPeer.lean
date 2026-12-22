import Kernel.Proofs.ProcessSwitchRestart
import Kernel.Proofs.ProcessSwitchChoose

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord ChangeBytes)
open SlotModel.FaultDispatch (SurvivorBytes)
open SlotModel.ProcessRun.Orphan (frame_live)
open Assembly.Slice (PeerFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l j : Nat} {i v : Fin 16} {u : Option (Fin 16)}
  {ret ip result : Addr} {status : BitVec 32} {P : PlatformState → Prop}

structure Retained (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (P : PlatformState → Prop) : Prop where
  live : ∀ {a}, P a → Transport.live ProcessRun.lm a i
  peer : ∀ {a c : PlatformState}, P a → PeerFrame i a.cpu.external c.cpu.external → P c
  survivor : ∀ {a c : PlatformState}, P a → Frame (SurvivorBytes i) a.cpu.external c.cpu.external → P c
  install : ∀ {a c t v o ret}, P a → Installed w e sig b a v o ret t c → P c

theorem retainedIssue (kind : status = 1 ∨ status = 2) :
    Retained w e sig b i (SavedIssue w e sig b j i ip result status) := by
  refine ⟨?_,fun h f => h.held f.held,fun h f => h.survivor f,?_⟩
  · intro a h
    exact (frame_live (c := a) (.refl _) i).mpr (kind.imp h.state.trans h.state.trans)
  intro a c t v o ret h pick
  exact h.held (pick.frame.mono fun _ hp => ChangeBytes.held o hp)

def PeerVisit (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (P : PlatformState → Prop) (k l : Nat) : Prop :=
  ∃ d, k < d ∧ d < l ∧ (traceWith e sig b d).cpu.CPL = 3 ∧ P (traceWith e sig b d)

def PeerStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (P : PlatformState → Prop) (k l : Nat) : Prop :=
  PeerVisit e sig b P k l ∨
    ∃ t a, k < t ∧ t < l ∧ P a ∧ WaitingScan w e sig b t a none 0x2071d0 ∧
      SlotModel.Schedule.RoundEntry 0x2071d0 (view a)

private theorem retainedStep {t : Nat} (keep : Retained w e sig b i P) (old : P x)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (lo : k < t) (ne : i ≠ v)
    (out : PeerArrival w e sig b v t x l ∨ Restart w e sig b v t x l) :
    PeerStep w e sig b P k l := by
  rcases out with ⟨d,y,td,dl,act,cpu,fr,_⟩ | ⟨d,y,td,dl,wait,round,fr⟩
  · have lt : d < l := by
      apply (Nat.eq_or_lt_of_le dl).resolve_left
      intro eq
      subst d
      rw [← act] at cpu
      exact ne (Option.some.inj (stop.2.symm.trans cpu.ready.slot.active))
    left
    exact ⟨d,by omega,lt,by rw [act]; exact cpu.ready.slot.user.cpl,
      by rw [act]; exact keep.peer old (fr i ne)⟩
  exact .inr ⟨d,y,by omega,dl,keep.survivor old (fr i ne (keep.live old)),wait,round⟩

theorem peerStep (keep : Retained w e sig b i P) (old : P x)
    (stop : ProcessView.User (traceWith e sig b) l i) (le : k ≤ l) (ne : i ≠ v)
    (p : ParkFacts w e sig b u ret false k x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    PeerStep w e sig b P k l := by
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨o,d,c,lo,hi,_,inst⟩ :=
      installByUser p kernel (allowed.imp_right And.right) pick run le stop.1
    apply retainedStep keep (keep.install old inst) stop lo ne
    have bound := Nat.le_of_lt hi
    exact (peerLanding inst.landing bound stop.1).imp_right fun bad =>
      restart inst.landing bad bound stop.1
  obtain ⟨q,z,d,c,lo,bound,hi,scan,word,point,fr⟩ :=
    trapInstallByUser p allowed ctx pick run le stop.1
  have past : k < d := by omega
  apply retainedStep (x := c) keep (keep.peer old (fr.peer i)) stop past ne
  have live := (frame_live (c := x) (.refl _) v).mpr (.inl run)
  have status := (p.peers v live).2.frame (fr.peer v)
  have current : stateWord c.cpu.external v = 1 := (fr.peer v).state.trans run
  exact (peerTrapLanding point scan allowed current status (Nat.le_of_lt hi) stop.1).imp_right
    fun bad => trapRestart point scan allowed word bad (Nat.le_of_lt hi) stop.1

end Kernel.Proofs.Direct.ProcessSwitch
