import Kernel.Proofs.ProcessPipeCallLocal
import Kernel.Proofs.ProcessRingsLocal
import Kernel.Proofs.ProcessRingsKeepZero
import Kernel.Proofs.ProcessRingsReadStop
import Kernel.Proofs.UserCopyTrackReplayCore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.success
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.return_value
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.success
copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.return_value
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions (awsInterruptProfile)
open Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {K : Addr → Prop} {J : Addr → UInt8 → Prop} {x y z : View}
  {a c d start : PlatformState} {o : StepObs} {j n t u : Nat} {p : Fin 16}
  {s ret : Addr} {Q : View → Prop} {P : Check} {test : CopyGuard.Caller.Test}

structure ReadKeep (K : Addr → Prop) : Prop where
  park : ∀ q, ParkKeep q → K q
  stack : ∀ q, K q → ¬ StackCopy.KStack q
  nmi : ∀ q, K q → ¬ NmiFrameBytes awsInterruptProfile q
  avoid : ∀ p, ReadAvoid (NonRow K) p

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadKeep.parked : ReadKeep ParkKeep :=
  ⟨fun _ h => h,park_kstack,fun _ h => h.nmi,fun p =>
    ⟨fun _ h => h.1.nmi,fun _ h => ParkKeep.nonRow_head p (by omega),
      fun _ h => ParkKeep.nonRow_count p h⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadKeep.phys : ReadKeep PhysKeep :=
  ⟨fun _ h => h.phys,phys_kstack,fun _ h => h.nmi,fun p =>
    ⟨fun _ h => h.1.nmi,fun _ h => PhysKeep.nonRow_head p (by omega),
      fun _ h => PhysKeep.nonRow_count p h⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadKeep.phys0 : ReadKeep PhysKeep0 :=
  ⟨fun _ h => h.phys0,phys0_kstack,fun _ h => h.nmi,fun p =>
    ⟨fun _ h => h.1.nmi,fun _ h => PhysKeep0.nonRow_head p (by omega),
      fun _ h => PhysKeep0.nonRow_count p h⟩⟩

abbrev ReadRowCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (u : Nat) (start : PlatformState) :=
  CodeCheck (fun _ => False) J w e sig
    (WithRx (WithRows (TameKcS C (NonRow K) (fun _ => False) J w e sig) w e sig u start))

theorem ConsumeSlot.rowCheck (hit : ConsumeSlot C (NonRow K) J w e sig p j a t c d o)
    (pre : Span e sig P u start j a) : ReadRowCheck C K J w e sig u start t c d o := by
  have localRead := hit.1.prior pre
  have code := localRead.1
  refine ⟨⟨code.1.1,⟨⟨code.1.2.1,hit.2⟩,?_⟩,code.1.2.2⟩,code.2⟩
  rintro b actual cov k m rfl first last
  exact (localRead.2 b actual cov).rows first last rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem TameKcR.nonRow (h : TameKcR C K e sig t c d o) :
    TameKcR C (NonRow K) e sig t c d o :=
  ⟨⟨fun q v mem hq => h.1.1 q v mem hq.1,h.1.2⟩,h.2⟩

theorem CodeCheck.readRows (hw : valid w) (keep : ReadKeep K)
    (h : CodeCheck (fun _ => False) J w e sig
      (WithRx (TameKcS C K (fun _ => False) J w e sig)) t c d o) :
    ReadRowCheck C K J w e sig u start t c d o := by
  obtain ⟨⟨tame,slot⟩,rx⟩ := h.check
  exact ⟨⟨h.1.1,⟨⟨tame.nonRow,slot⟩,LocalRowEdge.ofTrap hw h.1.1.1
    (fun q v mem hq => tame.1.1 q v mem (keep.park q hq))⟩,rx⟩,h.2⟩

omit [Kernel.Proofs.NetworkConfig] in
open StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead in
theorem readReturnTrack (keep : ReadKeep K) (h : SysRead.Caller s ret x) (st : SysRead.Stack s)
    (sp : y.regs[4] = s) (words : Direct.UserCopy.Words (s+8) ret x y.ram)
    (bx : y.regs[3] = bump n) (commit : Pipe.ConsumePost p n y z)
    (done : ∀ t, SysRead.Returned s ret (bump n) x t → t.ram = Pipe.consumeRam p n y.ram → Q t) :
    HighCert.ATrackUS (fun _ => False) w C K (fun _ => False) J 10 z Q := by
  have saved : Direct.UserCopy.Words (s+8) ret x z.ram := by
    refine UserCopy.Words.frame words h.upper (commit.frame.mono ?_)
    intro q hq
    have lo := st.lo
    have addr := st.words_nat
    have fromPipe := Pipe.head_nat p
    unfold Window at hq ⊢
    omega
  have tail := return_value h ((commit.regs 4 (by decide) (by decide)).trans sp)
    saved (success commit.pc)
  refine (HighCert.ATrackUS.ofStack tail keep.stack).weaken ?_
  rintro t ⟨back,mem⟩
  rw [commit.regs 3 (by decide) (by decide),bx] at back
  exact done t back (mem.trans commit.ram)

end Kernel.Proofs.Direct.SlotModel.SysTransition
