import Kernel.Proofs.SysCallDup2Exit
import Kernel.Proofs.SysCallDup2Keep
import Kernel.Proofs.SysCallDescDispatch
import Kernel.Proofs.AssemblyStrongDispatch
import Kernel.Proofs.AssemblyStrongFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords number)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin AnswerAt AnswerWords GuardBytes
  AtDispatchEntry IssuedCall PidStep ScheduledAnswer)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains fixed_high fixed_low)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet (HP liftH)
open Kernel.Proofs.Direct.Assembly.Slice (StrongTick StrongCosted RowWith AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {ip : Addr} {j k l n t : Nat} {o : StepObs}
  {u x y : View} {m r : Ram} {dd old : Fin 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem dup2_handler_frame (fresh : Fresh i u y) (h : SysTransition.Handler y 28 0x200cae x) :
    Frame Records y.ram x.ram := by
  rw [h.mem,SysTransition.pushed,fresh.spAt]
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro q hq lo hi
  change 0x123ff10 ≤ q.toNat at lo
  exact Nat.not_le_of_lt (Nat.lt_trans hq.2 (by decide)) lo

omit [Kernel.Proofs.NetworkConfig] in
theorem toDup2Entry {z : View} (fresh : Fresh i u y) (h : SysTransition.Handler y 28 0x200cae x)
    (mt : Matches x z) :
    Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) u.ram z.ram := by
  apply Frame.trans (m' := y.ram)
  · exact fresh.frame.mono fun _ hq => hq.2
  apply Frame.trans (m' := x.ram)
  · rw [h.mem,SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    change q.toNat < 0x123ff10 + 8 at hi
    exact hq.2.2.1 ⟨by omega,by omega⟩
  · exact mt.mem.mono fun _ hq => hq.1

theorem tablesAtDup2 (fresh : Fresh i u y) (h : SysTransition.Handler y 28 0x200cae x)
    (mt : Matches x (view c)) (rt : RuntimeTables w u.ram) (rd : Ready w e c) :
    RuntimeTables w c.cpu.external := by
  apply rt.fields ((toDup2Entry fresh h mt).mono fun _ hp =>
    ⟨Records.input (Kernel.Proofs.Direct.FsRun.TableBytes.records hp),
      FsRecovery.SysClose.tables_outside hp i⟩)
  intro p lo hi _
  exact rd.present p (Records.input ⟨by omega,by omega⟩)

def Dup2Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t a c o => PidStep w e sig t a c o ∨ Kernel.Proofs.Registry.PC.Avoid.Step HP w e sig t a c o ∨
    ∃ U, Kernel.Proofs.Registry.PC.Avoid.Step (ReleaseP U) w e sig t a c o

omit [Kernel.Proofs.NetworkConfig] in
theorem retains_files (fr : Frame Kernel.Proofs.Registry.fileBytes m r) : Retains m r := by
  refine ⟨?_,?_⟩
  · intro q f _
    have eq := (FsRun.SameChannels.of_files fr).fd q f
    exact ⟨by rw [FsRun.fd_low,FsRun.fd_low,eq],eq.symm⟩
  · intro a live
    rw [(FsRun.file_headers fr).1] at live ⊢
    exact ⟨live,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem RetainsExcept.then {m' : Ram} (g : RetainsExcept i dd m r) (h : Retains r m') :
    RetainsExcept i dd m m' := by
  refine ⟨?_,g.files.trans h.files⟩
  intro q f ne nz
  obtain ⟨lo,full⟩ := h.slot q f nz
  have mid : number r q f ≠ 0 := by unfold number at nz ⊢; rw [← lo]; exact nz
  obtain ⟨lo',full'⟩ := g.slot q f ne mid
  exact ⟨lo.trans lo',full.trans full'⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem alias_files {m' r' : Ram} (f1 : Frame Kernel.Proofs.Registry.fileBytes m' m)
    (al : Fcntl.Alias m r i dd old) (f2 : Frame Kernel.Proofs.Registry.fileBytes r r') :
    Fcntl.Alias m' r' i dd old := by
  have e2 := (FsRun.SameChannels.of_files f2).fd i dd
  have e1 := (FsRun.SameChannels.of_files f1).fd i old
  have n1 : ramReadU16 r' (fdAddr lm i dd) = ramReadU16 r (fdAddr lm i dd) := by
    rw [FsRun.fd_low,FsRun.fd_low,e2]
  have n2 : ramReadU16 m (fdAddr lm i old) = ramReadU16 m' (fdAddr lm i old) := by
    rw [FsRun.fd_low,FsRun.fd_low,e1]
  refine ⟨n1.trans (al.number.trans n2),fun h => ?_⟩
  rw [e1] at h
  have g := al.marker h
  rw [e2] at g
  exact g

omit [Kernel.Proofs.NetworkConfig] in
theorem throughDup2Sweep {x d : PlatformState} {owner : FsRun.Owners}
    (history : Kernel.Proofs.Registry.ChannelState (traceWith e sig b) k owner)
    (atX : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (RunGuardCold.AnswerChannels.Pass (UsedAt d.cpu.external)) k x l d)
    (keep : RetainsExcept i dd x.cpu.external d.cpu.external)
    (al : Fcntl.Alias x.cpu.external d.cpu.external i dd old)
    (rt : RuntimeTables w d.cpu.external) : FsRun.Channels (traceWith e sig b) l owner := by
  obtain ⟨_,atD,steps⟩ := path.traced atX cov
  have le := FaultDispatch.RolesCut.span_le path
  subst atX
  subst atD
  have roles := FaultDispatch.RolesCut.through (s := traceWith e sig b) le
    (fun a lo hi old => ⟨(steps a lo hi).1.step old,(steps a lo hi).2.1⟩) history.roles
  refine dup2Channels keep al.number al.marker rt history.channels history.seen le ?_ roles ?_ ?_
  · exact FaultDispatch.RolesCut.shrink_through (s := traceWith e sig b) le
      (fun a lo hi => (steps a lo hi).1.shrinks)
  · intro _ _ _ _ a lo hi _ bad
    exact ((steps a lo hi).2.1 bad).elim
  · intro a lo hi
    exact (steps a lo hi).2.2

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
