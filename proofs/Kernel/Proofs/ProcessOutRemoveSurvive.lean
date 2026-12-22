import Kernel.Proofs.ProcessOutRemoveIntact
import Kernel.Proofs.ProcessOutRemoveFrame
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.FamilyExecCommitSize

namespace Kernel.Proofs.Direct.ProcessOutside.PutKeptIntact
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open Direct.FsRecovery.Inode (Ready Stack saved saved_frame saved_high)
open SlotModel.FsRecovery.Inode (output)
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {m n r : Ram} {i j : Nat} {s bp : Addr}

local instance (m : Ram) (k : Nat) : Decidable (Ready m k) := by
  unfold Ready
  infer_instance

theorem input (p : Addr) (hp : PutKeptIntact m i p) : Inputs p := by
  rcases hp with (base | ⟨table,_⟩) | ⟨table,_⟩
  · exact PutKept.input _ base
  all_goals
    unfold Window at table
    exact .inl (.inl (by omega))

theorem savedId (hi : i < 256) (st : Stack s) (m : Ram) (bp : Addr) :
    inoId (saved m s bp) i = inoId m i := by
  have := inodeAddr_bounds hi
  exact (saved_frame st m bp).load_below (by decide : 0x629300 ≤ 2^64) (saved_high st) (by omega)

theorem savedReady (hi : i < 256) (st : Stack s) (m : Ram) (bp : Addr) :
    Ready (saved m s bp) i ↔ Ready m i := by
  have b := inodeAddr_bounds hi
  have a : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have eq : inoNlink (saved m s bp) i = inoNlink m i :=
    (saved_frame st m bp).load_below (by decide : 0x629300 ≤ 2^64) (saved_high st) (by omega)
  have ra : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  have refs : inoRefs (saved m s bp) i = inoRefs m i :=
    (saved_frame st m bp).load_below (by decide : 0x629300 ≤ 2^64) (saved_high st) (by omega)
  unfold Ready
  rw [savedId hi st,eq,refs]

theorem intact (stop : ¬ Ready m i) (p : Addr) (table : Window 0x222ae0 0x206800 p) :
    PutKeptIntact m i p := by
  by_cases root : i = 0
  · exact .inl (.inl (.inr ⟨table,.inr (.inr (.inr root))⟩))
  by_cases empty : inoId m i = 0
  · exact .inr ⟨table,empty⟩
  by_cases linked : inoNlink m i = 0
  · exact .inl (.inr ⟨table,fun z => stop ⟨root,empty,linked,z⟩⟩)
  exact .inl (.inl (.inr ⟨table,.inr (.inr (.inl linked))⟩))

theorem surviving (hi : i < 256) (hj : j < 256) (st : Stack s)
    (live : j = 0 ∨ inoId (output m s bp i) j ≠ 0 ∨ inoSize (output m s bp i) j ≠ 0)
    (p : Addr) (hp : Window (inodeAddr j).toNat 8296 p) : PutKeptIntact m i p := by
  have b := inodeAddr_bounds hj
  have table : Window 0x222ae0 0x206800 p := by unfold Window at hp ⊢; omega
  by_cases eq : i = j
  case neg =>
    have apart := inodeAddr_apart hi hj eq
    exact .inl (.inl (.inr ⟨table,.inl (by unfold Window at hp ⊢; omega)⟩))
  subst j
  refine intact ?_ p table
  intro ready
  have yes := (savedReady hi st m bp).mpr ready
  simp only [SlotModel.FsRecovery.Inode.output,ite_eq_left yes] at live
  rcases live with root | gen | bytes
  · exact ready.1 root
  · exact gen (ProcessFiles.clearGeneration hi _)
  · exact bytes (SlotModel.FsRecovery.Close.clearSlot_size _ hi)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {o : StepObs} {P : Addr → Prop}

variable [Kernel.Proofs.NetworkConfig]

theorem poolStep (hw : valid w) (hit : Avoid.OtherStep P w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external :=
  (SlotModel.ClockRow.checkedOutside hit.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside hw hp

end Kernel.Proofs.Direct.ProcessOutside.PutKeptIntact
