import Kernel.Proofs.ProcessSwitchRestartReads
import Kernel.Proofs.ProcessSwitchPeer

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
  {q : Nat} {a : PlatformState} {ret ip sp result : Addr} {status : BitVec 32} {P : PlatformState → Prop}

structure RetainsReads (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (P : PlatformState → Prop) : Prop where
  live : ∀ {a}, P a → Transport.live ProcessRun.lm a i
  peer : ∀ {a c : PlatformState}, P a → PeerFrame i a.cpu.external c.cpu.external →
    Frame (UserState.Reads i) a.cpu.external c.cpu.external → P c
  survivor : ∀ {a c : PlatformState}, P a → Frame (SurvivorBytes i) a.cpu.external c.cpu.external →
    Frame (UserState.Reads i) a.cpu.external c.cpu.external → P c
  install : ∀ {a c k t v o ret}, P a → Installed w e sig b a v o ret t c →
    Span e sig (ParkInstallTick e sig (Schedule.ChangeDetail w e sig o)) k a t c → P c

theorem retainedWaiting (kind : status = 1 ∨ status = 2) :
    RetainsReads w e sig b i (Waiting w e sig b j i ip result status q) :=
  ⟨fun h => (retainedIssue kind).live h.saved,
    fun h fr mem => ⟨h.saved.held fr.held,h.reads.trans mem⟩,
    fun h fr mem => ⟨h.saved.survivor fr,h.reads.trans mem⟩,
    fun h inst path => h.installed inst path⟩

theorem retainedFresh :
    RetainsReads w e sig b i (WaitingFresh i ip sp a) := by
  refine ⟨?_,fun h fr mem => h.peer fr mem,?_,fun h inst path => h.installed inst path⟩
  · intro x h
    exact (frame_live (c := x) (.refl _) i).mpr (.inl h.ready)
  intro x y h fr mem
  have kept := fr.mono (Q := SlotModel.ProcessRun.Orphan.identity i) fun _ hp => .inr hp
  exact ⟨h.context.frame (fr.mono fun _ hp => .inl hp),
    (SlotModel.ProcessRun.Orphan.identity_state kept).trans h.ready,h.reads.trans mem⟩

private theorem readsStep {t : Nat} (keep : RetainsReads w e sig b i P) (old : P x)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (lo : k < t) (ne : i ≠ v)
    (out : PeerArrival w e sig b v t x l ∨ RestartReads w e sig b v t x l) :
    PeerStep w e sig b P k l := by
  rcases out with ⟨d,y,td,dl,act,cpu,fr,mem⟩ | ⟨d,y,td,dl,wait,round,fr⟩
  · have lt : d < l := by
      apply (Nat.eq_or_lt_of_le dl).resolve_left
      intro eq
      subst d
      rw [← act] at cpu
      exact ne (Option.some.inj (stop.2.symm.trans cpu.ready.slot.active))
    left
    exact ⟨d,by omega,lt,by rw [act]; exact cpu.ready.slot.user.cpl,
      by rw [act]; exact keep.peer old (fr i ne) (mem i)⟩
  obtain ⟨keepFr,mem⟩ := fr i ne (keep.live old)
  exact .inr ⟨d,y,by omega,dl,keep.survivor old keepFr mem,wait,round⟩

theorem peerReadsStep (keep : RetainsReads w e sig b i P) (old : P x)
    (stop : ProcessView.User (traceWith e sig b) l i) (le : k ≤ l) (ne : i ≠ v)
    (p : ParkFacts w e sig b u ret false k x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    PeerStep w e sig b P k l := by
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨o,d,c,lo,hi,path,inst⟩ :=
      installByUser p kernel (allowed.imp_right And.right) pick run le stop.1
    apply readsStep keep (keep.install old inst path) stop lo ne
    have bound := Nat.le_of_lt hi
    exact (peerLanding inst.landing bound stop.1).imp_right fun bad =>
      restartReads inst.landing bad bound stop.1
  obtain ⟨q,z,d,c,lo,bound,hi,scan,word,point,fr⟩ :=
    trapInstallByUser p allowed ctx pick run le stop.1
  have past : k < d := by omega
  apply readsStep (x := c) keep (keep.peer old (fr.peer i) (fr.reads i)) stop past ne
  have live := (frame_live (c := x) (.refl _) v).mpr (.inl run)
  have status := (p.peers v live).2.frame (fr.peer v)
  have current : stateWord c.cpu.external v = 1 := (fr.peer v).state.trans run
  exact (peerTrapLanding point scan allowed current status (Nat.le_of_lt hi) stop.1).imp_right
    fun bad => trapRestartReads point scan allowed word bad (Nat.le_of_lt hi) stop.1

theorem waitingPeerStep (old : Waiting w e sig b j i ip result 2 q x)
    (stop : ProcessView.User (traceWith e sig b) l i) (le : k ≤ l) (ne : i ≠ v)
    (p : ParkFacts w e sig b u ret false k x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1) :
    PeerStep w e sig b (Waiting w e sig b j i ip result 2 q) k l :=
  peerReadsStep (retainedWaiting (.inr rfl)) old stop le ne p pick run

end Kernel.Proofs.Direct.ProcessSwitch
