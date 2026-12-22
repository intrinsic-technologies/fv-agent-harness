import Kernel.Proofs.FamilyExecCommitSweep
import Kernel.Proofs.RegistryPCChannels

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.FsRun (poolWords RuntimeTables TableBytes Records Owners number fd_low)
open Direct.ProcessRun (RoleBytes Roles role_eq live_before)
open SlotModel.FsRecovery.Close (Exit UsedAt NoAllocation Retains)
open Kernel.Proofs.Registry (ChannelState)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l : Nat} {o : StepObs}
  {U : Fin 4 → Prop} {x y z : View} {owner : Owners}

theorem ExecSweepTick.roles (h : ExecSweepTick i U w e sig k a c o) :
    Frame RoleBytes a.cpu.external c.cpu.external :=
  h.1.frame.mono fun _ hp => .inl hp

theorem execSweepRoles (path : Span e sig (ExecSweepTick i U w e sig) k a l c)
    (state : traceWith e sig b k = a) (covered : CoveredPrefix e sig b k)
    (other : i ≠ 0) (roles : Roles (traceWith e sig b) k) :
    Roles (traceWith e sig b) l := by
  induction path with
  | zero => exact roles
  | snoc path edge tick ih =>
    obtain ⟨cov,atEnd,_⟩ := path.traced state covered
    apply ih.advance
    · rw [atEnd,(edge.actual atEnd cov).2.1]
      exact .frame (ExecSweepTick.roles tick)
    · rw [atEnd]
      exact fun _ pc => ExecSweepTick.peer tick (Ne.symm other) pc

theorem execSweepChannels (path : Span e sig
    (ExecSweepTick i (UsedAt (FsRecovery.Close.output y true 0x123fe98 i)) w e sig) k a l c)
    (state : traceWith e sig b k = a) (covered : CoveredPrefix e sig b k)
    (other : i ≠ 0) (history : ChannelState (traceWith e sig b) k owner)
    (start : Matches y (view a)) (tables : RuntimeTables w y.ram)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) (finish : Matches z (view c)) :
    ChannelState (traceWith e sig b) l owner := by
  obtain ⟨_,atEnd,steps⟩ := path.traced state covered
  have le : k ≤ l := path.fold (fun j _ => k ≤ j) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  have roles := execSweepRoles path state covered other history.roles
  obtain ⟨t,early,user⟩ := history.seen
  refine ⟨⟨t,Nat.le_trans early le,user⟩,roles,?_⟩
  have pre : Frame TableBytes (traceWith e sig b k).cpu.external y.ram := by
    rw [state]
    exact fun p hp => (start.mem p (Records.input (TableBytes.records hp))).symm
  have post : Frame Records z.ram (traceWith e sig b l).cpu.external := by
    rw [atEnd]
    exact finish.mem.mono fun _ hp => Records.input hp
  have tab := post.mono (Q := TableBytes) fun _ hp => TableBytes.records hp
  have retained := ((Retains.of_frame pre).trans (out.effect.retains execSweepRoom)).trans
    (Retains.of_frame tab)
  have latest := (out.effect.runtime execSweepRoom tables).frame post
  refine retained.channelsUsed latest history.channels history.seen le ?_ roles ?_ ?_
  · have fr : Frame RoleBytes a.cpu.external c.cpu.external :=
      path.fold (fun _ d => Frame RoleBytes a.cpu.external d.cpu.external) (.refl _)
        fun _ _ _ _ prev _ tick => prev.trans (ExecSweepTick.roles tick)
    rw [state,atEnd]
    exact fun q => live_before (role_eq fr q (by decide) (by decide))
  · intro q d nz flag
    apply execSweepSkips path state covered
    apply out.effect.unmarked (q := q) (d := d) execSweepRoom
    · unfold number at nz ⊢
      rw [fd_low,(TableBytes.channels tab).fd,← fd_low]
      exact nz
    · rw [(TableBytes.channels tab).fd]
      exact flag
  · intro j lo hi q used
    apply ExecSweepTick.noAlloc (steps j lo hi) q
    rw [← out.ram]
    exact NoAllocation.of_frame tab q used

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
