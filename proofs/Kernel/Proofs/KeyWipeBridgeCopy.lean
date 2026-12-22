import Kernel.Proofs.EntryRestoreHandoffEnter
import Kernel.Proofs.ConsoleRunStoreOp
import Kernel.Proofs.KeyWipeBridgeSteps
import Kernel.Proofs.KeyWipePairHistorySteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

open EntryRestore

theorem HandoffStep.pageStore (chk : Console.PageStore.Checked w e sig i a c o)
    (edge : Edge e sig i a c o) : HandoffStep e sig i a c o := by
  have tracked := chk.tracked
  cases chk with
  | enter pre t => exact .ofQuiet (.enter pre.toReady t) edge
  | leave _ t => exact .ofQuiet (.leave t) edge
  | issue op wit =>
    obtain ⟨_,issue,svc⟩ := wit.bus
    have ready := wit.ready.raise (sig i)
    refine ⟨edge,tracked.quiet,tracked.uart,
      Eq.trans (congrArg (·.CPL) (issue.fixed svc)) ready.cpu.core.priv,
      _,issue.uniform.1.ram,?_⟩
    rw [issue.ram,op.effect,(raised_fields (sig i) a).2.2.2.2.1]
    intro p hp
    apply memStore_getElem?_of_ne
    intro l hl eq
    have z : l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
    subst l
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at eq
    have inside : Rep.Wipe.page.area p := eq ▸ op.inside
    apply (Rep.Wipe.separated inside wit.ready.cpu.world).2.1
    unfold Ena.Config.writable Ena.Config.bar0Range at hp
    rw [wit.ready.dma,wit.ready.bar] at hp
    exact hp

theorem WipeCpu.pageStore (chk : Console.PageStore.Checked w e sig i a c o) :
    a.cpu.CPL = 0 ∧ WipeCpu a.cpu c.cpu := by
  cases chk with
  | issue _ wit =>
    obtain ⟨_,issue,svc⟩ := wit.bus
    exact ⟨wit.ready.cpu.core.priv,(WipeCpu.raise a (sig i)).trans (.fixed (issue.fixed svc))⟩
  | enter pre t => exact ⟨pre.cpu.core.priv,.quiet (.enter pre.toReady t)⟩
  | leave _ t => exact ⟨NicExec.Quiet.ring (.leave t),.quiet (.leave t)⟩

theorem WipeCpu.erase {task : Rep.Wipe} (chk : Rep.Wipe.Checked w e sig task i a c o) :
    WipeCpu a.cpu c.cpu := by
  refine (WipeCpu.raise a (sig i)).trans ?_
  cases chk with
  | ordinary wit =>
    rw [wit.svc.cpu]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | enter _ _ t =>
    rw [t.enter.cpu]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | leave _ _ t =>
    rw [t.leave.cpu]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def CopyCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k u v out => Handoff.EntryCheck w e sig k u v out ∨
    Console.PageStore.Checked w e sig k u v out ∨ Rep.Wipe.Checked w e sig .boot k u v out

theorem CopyCheck.guard (h : NicExec.Guarded w e sig i a c o) : CopyCheck w e sig i a c o :=
  .inl (.inl h)

theorem CopyCheck.handoff (chk : CopyCheck w e sig i a c o) (edge : Edge e sig i a c o) :
    HandoffStep e sig i a c o := by
  rcases chk with entry | store | erase
  · rcases entry with g | r
    · exact .guarded g edge
    · exact .rep r edge
  · exact .pageStore store edge
  · exact .rep erase edge

theorem CopyCheck.cpu (chk : CopyCheck w e sig i a c o) :
    a.cpu.CPL = 0 ∧ WipeCpu a.cpu c.cpu := by
  rcases chk with entry | store | erase
  · refine ⟨entry.ring,?_⟩
    rcases entry with g | r
    · exact .quiet g.1
    · exact .erase r
  · exact WipeCpu.pageStore store
  · exact ⟨erase.ring,.erase erase⟩

theorem CopyCheck.replays (chk : CopyCheck w e sig i a c o) :
    MacLog.Replays e (raiseSignal (sig i) a) :=
  chk.elim Handoff.EntryCheck.replays
    (fun r => r.elim Console.PageStore.Checked.replays Rep.Wipe.Checked.replays)

theorem CopyCheck.clean (chk : CopyCheck w e sig i a c o) : Clean e sig i a c o := by
  apply Clean.offStack
  intro ordinary p v hit
  rcases chk with entry | store | erase
  · exact entry.off_stack ordinary hit
  · exact store.off_stack ordinary hit
  · exact erase.off_stack ordinary hit

theorem HandoffRun.copy
    (path : Span e sig (Registry.PC.protect (CopyCheck w e sig)) i a j c)
    (timing : Rep.Wipe.Timing sig i (Resume.Pending a) n j)
    (clear : 0 < n → ¬ Resume.Pending c) : HandoffRun e sig n i a j c :=
  ⟨path.map (fun _ _ _ _ edge chk => chk.1.handoff edge),timing,clear⟩

end Kernel.Proofs.Direct.KeyHandoff
