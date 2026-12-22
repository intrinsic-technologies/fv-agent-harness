import Kernel.Proofs.FamilyVmMapLoggedHugePlan
import Kernel.Proofs.FamilyVmMapLoggedVm

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserImage (hugePages)
open Kernel.Proofs.Direct.SlotModel.UserImage (mapHugeJournal hugeBase)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base : PlatformState} {s : Fin 16} {i : Nat} {m : Ram}
  {t : Nat} {a d : PlatformState} {o : StepObs} {P : Addr → Prop}

theorem hugeStoresAvoid (chk : MapHugeLog w e sig s i m t a d o) (hi : i < hugePages s)
    (ws : ∀ p, P p → ¬ SlotModel.Workspace p)
    (nmi : ∀ p, P p → ¬ NmiFrameBytes awsInterruptProfile p)
    (low : ∀ p, P p → p.toNat < 2^32) :
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ P p := by
  intro q v mem hq
  obtain ⟨_,t',ht,eq,_⟩ := chk.1.1.trace.journal mem (ws q hq) (nmi q hq)
  have fit := (Kernel.Proofs.Direct.UserImage.large_fit s i).mpr hi
  obtain ⟨_,⟨_,lo,stop⟩,_⟩ := SlotMap.base2M_geometry s fit
  have lo' : (c6iMetalLayout.slotBase s).toNat ≤ (hugeBase s i).toNat :=
    Nat.le_trans (Nat.le_add_right _ _) lo
  have stop' : (hugeBase s i).toNat + hugePageSize ≤
      (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s := stop
  have bounds := (show ∀ u : Fin 16, 2^32 ≤ (c6iMetalLayout.slotBase u).toNat ∧
    (c6iMetalLayout.slotBase u).toNat + c6iMetalLayout.slotSize u ≤ 2^38 from by decide) s
  have e1 := congrArg BitVec.toNat eq
  have e2 : (hugeBase s i + bump t').toNat = (hugeBase s i).toNat + t' :=
    addr_sum _ _ (by omega)
  have := low q hq
  omega

theorem hugeStoresOffNic (hw : valid w) (chk : MapHugeLog w e sig s i m t a d o)
    (hi : i < hugePages s) :
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  hugeStoresAvoid chk hi (fun _ hp => SlotModel.Workspace.device hw hp)
    (fun _ hp nmi => InterruptFrame.off_nic hw nmi hp) (fun _ hp => nicLow hw hp)

theorem hugeStoresOffLayout (chk : MapHugeLog w e sig s i m t a d o) (hi : i < hugePages s) :
    ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig t) a) → ¬ DwordCompare.Write.layoutByte p :=
  hugeStoresAvoid chk hi
    (fun _ hp ws => by
      have := ws.bounds
      unfold DwordCompare.Write.layoutByte Direct.UserMap.layoutArea Window at hp
      omega)
    (fun _ hp nmi => by
      rw [InterruptFrame.inside] at nmi
      unfold DwordCompare.Write.layoutByte Direct.UserMap.layoutArea Window at hp
      omega)
    (fun _ hp => by
      unfold DwordCompare.Write.layoutByte Direct.UserMap.layoutArea Window at hp
      omega)

theorem MapHugeTameTick.roles (hw : valid w) (chk : MapHugeTameTick w e sig base s i m t a d o) :
    Frame Registry.roleBytes a.cpu.external d.cpu.external :=
  traceFrame chk.1.1.1 (fun p v mem hp => chk.1.1.2.1.2 p v mem (.inl (.inl hp)))
    (fun _ hp => by
      first
        | exact Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp))
        | exact Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp))
        | exact SlotModel.Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp)))

theorem MapHugeTameTick.files (hw : valid w) (chk : MapHugeTameTick w e sig base s i m t a d o) :
    Frame Registry.fileBytes a.cpu.external d.cpu.external :=
  traceFrame chk.1.1.1 (fun p v mem hp => chk.1.1.2.1.2 p v mem (.inl (.inr hp)))
    (fun _ hp => by
      first
        | exact Direct.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp))
        | exact Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp))
        | exact SlotModel.Inputs.stable hw (Registry.PC.Journal.kept_input (.inr hp)))

theorem MapHugeTameTick.guarded (hw : valid w) (chk : MapHugeTameTick w e sig base s i m t a d o) :
    RunService.GuardedCpu w e sig t a d o := by
  have tr := chk.1.1.1
  have log := tr.replays
  have off := hugeStoresOffNic hw chk.1 chk.2.2.2.2.2.2.2
  have empty : o.mmioWrites = [] := tr.trace.quiet.1.2.2
  refine ⟨⟨tr.priv.1,empty,?_,?_⟩,?_,log,
    (RunService.FlagSkip.ofSafe chk.2.2.2.2.2.2.1 : RunService.FlagSkip e sig t a d o)⟩
  · exact RunService.cpu_frame log (fun p u mem hp => off p u mem (.inl hp))
  · refine ⟨fun ev hit => by rw [empty] at hit; simp at hit,?_⟩
    exact RunService.cpu_frame log (fun p u mem hp => off p u mem (configNic hw hp))
  · exact RunService.cpu_frame log off

theorem MapHugeTameTick.resources (hw : valid w) (chk : MapHugeTameTick w e sig base s i m t a d o)
    (io : DwordCompare.Write.Resources a.cpu.external) :
    DwordCompare.Write.Resources d.cpu.external := by
  have tr := chk.1.1.1
  have fr : Frame DwordCompare.Write.layoutByte a.cpu.external d.cpu.external :=
    traceFrame tr (hugeStoresOffLayout chk.1 chk.2.2.2.2.2.2.2)
      (fun _ hp => Direct.Inputs.stable hw hp.records.input)
  have back := HighCert.replayPresent tr.trace.edge tr.replays
  exact io.keep fr (fun p _ hp => back p hp)

theorem MapHugeTameTick.tables (chk : MapHugeTameTick w e sig base s i m t a d o) :
    UserRun.TableFrame a d :=
  chk.1.1.1.descriptors

theorem MapHugeTameTick.vmLike (hw : valid w) (chk : MapHugeTameTick w e sig base s i m t a d o) :
    MapVmTick w e sig base t a d o :=
  ⟨chk.2.2.2.1,chk.2.2.2.2.1,chk.2.2.2.2.2.2.1,chk.roles hw,chk.files hw,chk.1.1.2.2.2,
    chk.1.1.2.2.1,chk.guarded hw,chk.resources hw,chk.1.1.1.prior,chk.tables⟩

end Kernel.Proofs.Direct.SlotModel.Selected
