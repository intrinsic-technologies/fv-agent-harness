import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.ProcessRingsTicks
import Kernel.Proofs.FsSyscallAvoidTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessRings (Quiet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s : TraceStates} {k j t : Nat} {b a c : PlatformState} {o : StepObs} {m r : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem headKeep (fr : Frame FsRun.Records m r) (q : Fin 16) :
    Pipe.head r q = Pipe.head m q := by
  have := Pipe.head_nat q
  refine fr.load (a := Pipe.headAddr q) (n := 32) ⟨by omega,by omega,?_⟩
  intro a lo hi
  unfold FsRun.Records
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem recordsQuiet (fr : Frame FsRun.Records (s t).cpu.external (s (t+1)).cpu.external)
    (p : ProcessView.Rings.Pipe) : Quiet s t p := by
  constructor
  · rw [countEq,countEq,countKeep fr]
  · unfold ProcessRings.head
    rw [headEq,headEq,headKeep fr]
  intro i hi
  have eq : ((0 : BitVec 32).toNat + i) % 4096 = i := by
    change (0 + i) % 4096 = i
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  rw [← eq,cellEq,cellEq]
  apply ProcessRings.readByte_frame fr
  unfold FsRun.Records
  rw [Pipe.ring_nat,Pipe.data_nat]
  omega

theorem pauseQuiet (irq : Trap.Interruption w e sig t (s t) (s (t+1)) o)
    (p : ProcessView.Rings.Pipe) : Quiet s t p :=
  recordsQuiet (FaultDispatch.AvoidTrap.pauseFrame (fun _ hp => FsRun.Records.input hp) irq) p

theorem pauseNotStore (irq : Trap.Interruption w e sig t a c o) :
    ¬ ((a.cpu.RIP = 0x20265b ∧ c.cpu.RIP = 0x202660) ∨
       (a.cpu.RIP = 0x202660 ∧ c.cpu.RIP = 0x202664)) := by
  cases irq with
  | enter p =>
    rw [p.trip.delivery.rip]
    rintro (⟨_,h⟩ | ⟨_,h⟩) <;> contradiction
  | leave p =>
    rw [p.trip.delivery.rip]
    rintro (⟨h,_⟩ | ⟨h,_⟩) <;> contradiction

def AwayFromRing (a : PlatformState) : Prop :=
  a.cpu.RIP ≠ 0x2028a2 ∧ a.cpu.RIP ≠ 0x2028b4 ∧ a.cpu.RIP ≠ 0x20265b

private def AtCount (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Prop :=
  AwayFromRing a ∧
  (a.cpu.Event_Blocked.NMI_BLOCKED = false → a.cpu.RIP = 0x202660) ∧
  (a.cpu.Event_Blocked.NMI_BLOCKED = true →
    ∀ z o, Edge e sig k a z o → z.cpu.RIP = 0x202660)

omit [Kernel.Proofs.NetworkConfig] in
private theorem awayCount (pc : a.cpu.RIP = 0x202660) : AwayFromRing a := by
  unfold AwayFromRing
  rw [pc]
  decide

private theorem pauseStep (h : AtCount e sig k a)
    (edge : Edge e sig k a c o) (irq : Trap.Interruption w e sig k a c o) :
    AtCount e sig (k+1) c := by
  cases irq with
  | enter p =>
    refine ⟨?_,fun free => by rw [p.trip.block.2] at free; contradiction,?_⟩
    · unfold AwayFromRing
      rw [p.trip.delivery.rip]
      decide
    intro _ z r next
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (p.trip.leave.symm.trans next)
    exact p.matchesView.pc.trans (h.2.1 p.trip.block.1)
  | leave p =>
    have pc := h.2.2 p.trip.block.2 _ _ edge
    exact ⟨awayCount pc,fun _ => pc,fun hi => by rw [p.trip.restore.unblocked] at hi; contradiction⟩

theorem pauseWindow (entry : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j)
    (pc : a.cpu.RIP = 0x202660) (free : a.cpu.Event_Blocked.NMI_BLOCKED = false)
    (path : Span e sig (Trap.Interruption w e sig) j a k c) :
    (c.cpu.Event_Blocked.NMI_BLOCKED = false → c.cpu.RIP = 0x202660) ∧
    AwayFromRing c ∧ ∀ t, j ≤ t → t < k →
      AwayFromRing (traceWith e sig b t) ∧
      ∀ p, Quiet (traceWith e sig b) t p := by
  let mark : Check := fun t x y r => Trap.Interruption w e sig t x y r ∧ AwayFromRing x
  have result := path.fold (fun l z => AtCount e sig l z ∧ Span e sig mark j a l z)
    ⟨⟨awayCount pc,fun _ => pc,fun h => by rw [free] at h; contradiction⟩,.zero _ _⟩
    (fun _ _ _ _ old edge irq =>
      ⟨pauseStep old.1 edge irq,old.2.snoc edge ⟨irq,old.1.1⟩⟩)
  refine ⟨result.1.2.1,result.1.1,?_⟩
  intro t lo hi
  have hit := (result.2.traced entry cov).2.2 t lo hi
  exact ⟨hit.2,pauseQuiet hit.1⟩

end Kernel.Proofs.Direct.ProcessPipeCall
