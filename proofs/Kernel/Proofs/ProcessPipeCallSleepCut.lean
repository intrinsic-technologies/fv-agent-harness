import Kernel.Proofs.BlockedOriginBound
import Kernel.Proofs.ProcessSwitchImage
import Kernel.Proofs.ProcessSwitchReady
import Kernel.Proofs.ProcessPipeUnselectedStrong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open ProcessSwitch PipeRetry
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
open SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure ScalarHandoff (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Slot) (j : Nat) (ip : Addr) (m : Nat) (a : PlatformState) : Prop where
  approach : Approach w e sig b m a
  peers : FreshPeers (traceWith e sig b) i j a
  owns : ∀ {k p wr t xs}, FirstUser (traceWith e sig b) k → j ≤ t → t < m →
    Commit (traceWith e sig b) k t p wr xs → owner p wr = i
  sleeping : stateWord a.cpu.external i = 2 →
    Waiting w e sig b j i ip (regRax (traceWith e sig b j).cpu) 2 j a ∧
    NoEarlier (traceWith e sig b) i j m

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i v : Slot} {ip : Addr} {k j u r m d : Nat}
  {p : Rings.Pipe} {wr : Bool}
local notation "run" => traceWith e sig b
local notation "checked" => Checked.Execution.traceWith e sig b

theorem ScalarHandoff.selected (first : FirstUser run k)
    (issue : ScalarIssue run k i j p wr) (span : FreshSpan run k i j u r m p wr)
    (peers : FreshPeers run i j a)
    (stop : (FreshPark w e sig b j i ip m a ∧
        ∀ t, u ≤ t → t < r → ∀ xs, ¬ Commit run k t p wr xs) ∨
      ∃ value, AnswerReady w e sig b (UserResources w) i value m a) :
    ScalarHandoff w e sig b i j ip m a := by
  refine ⟨?_,peers,?_,?_⟩
  · rcases stop with ⟨park,_⟩ | ⟨_,ready⟩
    · exact approachParked park.1
    exact approachAnswer ready
  · intro k' q v t xs other lo hi hit
    obtain rfl := other.unique first
    obtain ⟨rfl,ut,tr⟩ := span.only t lo hi _ _ _ hit
    obtain ⟨rfl,_⟩ := span.prefixOfCall.origin t ut tr _ _ hit
    exact issue.role.symm
  intro state
  rcases stop with ⟨park,empty⟩ | ⟨_,ready⟩
  · refine ⟨park.2.1,?_⟩
    intro k' q v other _ t lo hi xs hit
    obtain rfl := other.unique first
    obtain ⟨rfl,ut,tr⟩ := span.only t (Nat.le_of_lt lo) hi _ _ _ hit
    obtain ⟨rfl,_⟩ := span.prefixOfCall.origin t ut tr _ _ hit
    exact empty t ut tr xs hit
  exact (absurd (ready.runnable.symm.trans state) (by decide))

theorem ScalarHandoff.unselected (first : FirstUser run k)
    (quiet : ∀ t, j ≤ t → t < m → ∀ p wr xs, ¬ Commit run k t p wr xs)
    (peers : FreshPeers run i j a)
    (stop : FreshPark w e sig b j i ip m a ∨
      ∃ value r, AnswerReady w e sig b (UserResources w) i value m a ∧
        Waiting w e sig b j i ip value 1 r a) :
    ScalarHandoff w e sig b i j ip m a := by
  refine ⟨?_,peers,?_,?_⟩
  · rcases stop with park | ⟨_,_,ready,_⟩
    · exact approachParked park.1
    exact approachAnswer ready
  · intro k' q v t xs other lo hi hit
    obtain rfl := other.unique first
    exact (quiet t lo hi q v xs hit).elim
  intro state
  rcases stop with park | ⟨_,_,ready,_⟩
  · refine ⟨park.2.1,?_⟩
    intro k' q v other _ t lo hi xs hit
    obtain rfl := other.unique first
    exact quiet t (Nat.le_of_lt lo) hi q v xs hit
  exact (absurd (ready.runnable.symm.trans state) (by decide))

theorem ScalarHandoff.image (h : ScalarHandoff w e sig b i j ip m a)
    (eq : run j = checked j) (ne : v ≠ i) (lo : j < m) (hi : m ≤ d) :
    ImageCut w e sig b v j d := by
  have peers := h.peers v ne
  rw [eq] at peers
  obtain ⟨_,_,facts,_⟩ := h.approach
  refine ⟨m,lo,hi,?_⟩
  rw [facts.actual]
  exact ⟨h.approach,peers⟩

theorem ScalarHandoff.carry (h : ScalarHandoff w e sig b i j ip m a)
    (peer : PeerCarries) (eq : run j = checked j) (user : User checked j i)
    (lo : j < m) (gap : BlockFrame.Interior checked j m) :
    NewOrCarried w e sig b i j m a := by
  intro v blocked
  by_cases same : v = i
  · subst v
    obtain ⟨wait,quiet⟩ := h.sleeping blocked.1
    rw [eq] at wait
    exact .inl ⟨rfl,ip,lo,fun t lt hi cur => gap t lt hi cur.1,wait.saved,
      fun _ => wait.reads,quiet⟩
  have peers := h.peers v same
  rw [eq] at peers
  exact .inr (peer blocked same user (Nat.le_of_lt lo) gap peers.1 peers.2.1 h.owns)

end Kernel.Proofs.Direct.ProcessPipeCall
