import Kernel.Proofs.RunGuardAnswerReclaim
import Kernel.Proofs.UserFaultRolesCut
import Kernel.Proofs.FsSyscallNoAllocUsed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.AnswerChannels
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch.RolesCut (ScanRole)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.FsRecovery.Close (Retains NoAllocation NoAllocationOn UsedAt)
open SlotModel.FaultDispatch.RolesCut (span_le through)
open Schedule (Logged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

def Fixed : Check := fun _ x y _ =>
  ScanRole x y ∧ Registry.PC.skip x ∧ Frame Registry.fileBytes x.cpu.external y.cpu.external

def Pass (U : Fin 4 → Prop) : Check := fun _ x y _ =>
  ScanRole x y ∧ Registry.PC.skip x ∧ NoAllocationOn U x.cpu.external y.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c z d : PlatformState} {k l j t m : Nat} {P : Check}
  {owner : FsRun.Owners} {U : Fin 4 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem logged (path : Span e sig (Logged e sig P) k x l y) :
    Span e sig Fixed k x l y :=
  path.map fun _ _ _ _ _ h => ⟨.inl h.1.2.roles,h.2,h.1.2.files⟩

theorem orphan (path : Span e sig (Log.Step w e sig) k x l y) :
    Span e sig Fixed k x l y :=
  path.map fun _ _ _ _ _ h => ⟨h.1.roles,h.2,h.1.files⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.pass (path : Span e sig Fixed k x l y) : Span e sig (Pass U) k x l y :=
  path.map fun _ _ _ _ _ h => ⟨h.1,h.2.1,(NoAllocation.ofFile h.2.2).on U⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.files (path : Span e sig Fixed k x l y) :
    Frame Registry.fileBytes x.cpu.external y.cpu.external :=
  path.fold (fun _ a => Frame Registry.fileBytes x.cpu.external a.cpu.external) (.refl _)
    fun _ _ _ _ fr _ h => fr.trans h.2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem Fixed.retains (path : Span e sig Fixed k x l y) : Retains x.cpu.external y.cpu.external := by
  have fr := Fixed.files path
  refine ⟨?_,?_⟩
  · intro i f _
    have eq := (FsRun.SameChannels.of_files fr).fd i f
    exact ⟨by rw [FsRun.fd_low,FsRun.fd_low,eq],eq.symm⟩
  · intro a live
    rw [(FsRun.file_headers fr).1] at live ⊢
    exact ⟨live,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem join (before : Span e sig Fixed k x l y)
    (sweep : Span e sig (Pass (UsedAt c.cpu.external)) l y j c)
    (after : Span e sig Fixed j c m d) :
    Span e sig (Pass (UsedAt d.cpu.external)) k x m d := by
  have back := NoAllocation.ofFile (Fixed.files after)
  have middle : Span e sig (Pass (UsedAt d.cpu.external)) l y j c :=
    sweep.map fun _ _ _ _ _ h => ⟨h.1,h.2.1,fun a used => h.2.2 a (back a used)⟩
  exact (Fixed.pass before).trans (middle.trans (Fixed.pass after))

omit [Kernel.Proofs.NetworkConfig] in
theorem throughSweep (history : Registry.ChannelState (traceWith e sig b) k owner)
    (atX : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Pass (UsedAt d.cpu.external)) k x m d)
    (keep : Retains x.cpu.external d.cpu.external)
    (rt : FsRun.RuntimeTables w d.cpu.external) :
    Registry.ChannelState (traceWith e sig b) m owner := by
  obtain ⟨_,atD,steps⟩ := path.traced atX cov
  have le := span_le path
  have roles := through (s := traceWith e sig b) le
    (fun a lo hi old => ⟨(steps a lo hi).1.step old,(steps a lo hi).2.1⟩) history.roles
  obtain ⟨u,early,user⟩ := history.seen
  refine ⟨⟨u,Nat.le_trans early le,user⟩,roles,?_⟩
  have h : Retains (traceWith e sig b k).cpu.external (traceWith e sig b m).cpu.external := by
    rw [atX,atD]
    exact keep
  have latest : FsRun.RuntimeTables w (traceWith e sig b m).cpu.external := by
    rw [atD]
    exact rt
  refine h.channelsUsed latest history.channels history.seen le ?_ roles ?_ ?_
  · exact SlotModel.FaultDispatch.RolesCut.shrink_through (s := traceWith e sig b) le
      (fun a lo hi => (steps a lo hi).1.shrinks)
  · intro _ _ _ _ a lo hi _ bad
    exact ((steps a lo hi).2.1 bad).elim
  · intro a lo hi
    rw [atD]
    exact (steps a lo hi).2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem channels (history : Registry.ChannelState (traceWith e sig b) k owner)
    (atX : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (before : Span e sig Fixed k x l y)
    (sweep : Span e sig (Pass (UsedAt c.cpu.external)) l y j c)
    (kept : Retains y.cpu.external c.cpu.external)
    (after : Span e sig Fixed j c m d)
    (rt : FsRun.RuntimeTables w d.cpu.external) :
    Registry.ChannelState (traceWith e sig b) m owner :=
  throughSweep history atX cov (join before sweep after)
    (((Fixed.retains before).trans kept).trans (Fixed.retains after)) rt

end Kernel.Proofs.Direct.RunGuardCold.AnswerChannels
