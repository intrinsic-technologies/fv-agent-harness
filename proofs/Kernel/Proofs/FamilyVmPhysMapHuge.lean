import Kernel.Proofs.FamilyVmMapLoggedHugePlan
import Kernel.Proofs.FamilyVmMapLoggedPhysPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserAlloc (cursor2M)
open Kernel.Proofs.Direct.UserImage (hugePages)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall mapHugeCost mapHugeJournal HugeLive hugeBase)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b : PlatformState} {s : Fin 16} {i : Nat} {ret : Addr} {m : Ram}
  {t : Nat} {a d : PlatformState} {o : StepObs}

abbrev MapHugePhysLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (s : Fin 16)
    (i : Nat) (m : Ram) : Check :=
  NanoTime.Sys.WithControl (HighCert.KernelCode.Checked (fun _ => False) (mapHugeJournal s i m) w e sig
    (HighCert.LoggedCheck (s ≠ 0) HighCert.physKeep w e sig))

theorem hugeReadsPhys (chk : MapHugePhysLog w e sig s i m t a d o)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 s) : SysTransition.ReadsAt e sig t a := by
  by_cases hs : s = 0
  · intro v act ne
    exfalso
    apply ne
    have zero : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig t) a).cpu.CR3 = some 0 := by
      rw [(raised_fields (sig t) a).2.2.2.2.2.2.2.1,root,hs]
      exact Direct.Schedule.active_slot 0
    exact (Option.some.inj (act.symm.trans zero))
  · exact chk.1.2.1.1.2 hs

theorem hugeParkAvoidPhys (chk : MapHugePhysLog w e sig s i m t a d o) :
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a :=
  fun q v mem hq => chk.1.2.1.2 q v mem (HighCert.physKeep_park hq)

def MapHugePhysTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) (s : Fin 16) (i : Nat) (m : Ram) : Check := fun t a d o =>
  MapHugePhysLog w e sig s i m t a d o ∧ BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a ∧
    CheckedTick w e sig base t a d o ∧ StrongTick w e sig base t a d o ∧
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a ∧
    NicExec.SafeJournal (storesAt e (raiseSignal (sig t) a)) ∧ i < hugePages s

theorem MapHugePhysTick.ofLog (chk : MapHugePhysLog w e sig s i m t a d o) (hi : i < hugePages s)
    (rep : BootPair.ModelReplay w e sig t a) (reads : SysTransition.ReadsAt e sig t a) :
    MapHugePhysTick w e sig model s i m t a d o :=
  ⟨chk,rep,reads,
    ⟨⟨chk.1.1.priv.1,chk.2,.live chk.1.2.1.1.1,rep,.inl chk.1.1.trace.quiet.2⟩,
      SysTransition.guard_at ⟨chk.1.1,chk.1.2.1.1.1⟩ reads⟩,
    StrongTick.secure ⟨chk.1.1,chk.1.2.1.1.1⟩ chk.2 rep reads
      (SysTransition.park_before (hugeParkAvoidPhys chk) chk.1.1.replays) (fun _ _ no _ => no.elim),
    hugeParkAvoidPhys chk,physSafe chk.1.2.1.2,hi⟩

theorem MapHugePhysTick.tame (h : MapHugePhysTick w e sig model s i m t a d o) :
    MapHugeTameTick w e sig model s i m t a d o := by
  refine ⟨⟨⟨h.1.1.1,⟨h.1.1.2.1.1,?_⟩,h.1.1.2.2⟩,h.1.2⟩,h.2⟩
  intro q v mem kept
  exact h.1.1.2.1.2 q v mem (kept.imp_left fun hp => .inl (.inl hp))

end Kernel.Proofs.Direct.SlotModel.Selected
