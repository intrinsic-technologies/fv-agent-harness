import Kernel.Proofs.AssemblyExecMixed
import Kernel.Proofs.FamilyExecRouteScratch
import Kernel.Proofs.AssemblyPhysicalRoute
import Kernel.Proofs.SysTransitionQueued
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat OutsideTF)
open Direct.NetRun.DenialVisit (PhysicalEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall OutsideS ScheduledAnswer)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (ExecPreScratch ExecSpan)
open Assembly.Slice (CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a d : PlatformState}
  {k n k' l : Nat} {i : Fin 16} {ip : Addr}

structure ExecContext (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (l : Nat) (d : PlatformState) : Prop where
  ticks : Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) l d
  common : Assembly.Commons w e sig b l d
  registered : RunService.Registration e sig b l d
  resources : UserResources w d
  peers : Assembly.Slice.PeerState i d

theorem execContext {H : Direct.Invariant} (entry : PhysicalEntry H w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (pre : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) k' a)
    (ent : AtDispatchEntry w e sig b k i ip k' a)
    (path : ExecSpan w e sig b k' a l d) (sel : Selected w e i d)
    (frP : Frame (fun q => Inputs q ∧ ExecPre.outsidePre i q)
      (traceWith e sig b k).cpu.external d.cpu.external) :
    ExecContext w e sig b k i l d := by
  have src := entry.src
  have hb := entry.here.boot
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  have body := path.fresh.map (Q := RunGuardCold.ParkTick w e sig b)
    fun _ _ _ _ _ s => s.park hb.1
  have fr : Frame (OutsideS i ExecRouteScratch) (traceWith e sig b k).cpu.external d.cpu.external :=
    frP.mono fun _ hq => ⟨hq.1,hq.2.1,fun h => hq.2.2 (.inl h),fun h => hq.2.2 (.inr h)⟩
  have tabS : ∀ q, FsRun.TableBytes q → ¬ ExecRouteScratch q := by
    intro q hq hs
    rcases hq with md | ⟨j,hw⟩ | ⟨j,hw⟩ | ⟨j,hw⟩
    · unfold FsRun.Metadata Window at md
      unfold ExecRouteScratch ExecPreScratch Window at hs
      omega
    all_goals
      have := j.isLt
      unfold Window at hw
      unfold ExecRouteScratch ExecPreScratch Window at hs
      omega
  have resS : ∀ q, Assembly.Slice.ResourceBytes q → ¬ ExecRouteScratch q := by
    intro q hq hs
    rcases hq with hw | ⟨v,hw | hw | hw⟩
    · unfold Window at hw
      unfold ExecRouteScratch ExecPreScratch Window at hs
      omega
    all_goals
      have := v.isLt
      first | (unfold Direct.UserAlloc.brkArea at hw) | (unfold UserAlloc.brkArea at hw) | skip
      unfold Window at hw
      unfold ExecRouteScratch ExecPreScratch Window at hs
      omega
  have drvS : ∀ q, RunService.DriverWord q → ¬ ExecRouteScratch q := by
    intro q hq hs
    have rg := hq.range
    unfold ExecRouteScratch ExecPreScratch Window at hs
    omega
  have roleS : ∀ q, RoleBytes q → ¬ ExecRouteScratch q := by
    intro q hq hs
    obtain ⟨j,hw⟩ := hq
    have := j.isLt
    unfold Window at hw
    unfold ExecRouteScratch ExecPreScratch Window at hs
    omega
  obtain ⟨dev,regs⟩ := src.user.system.device.covered hb chk call.covered src.registered
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have fixK := ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hb.1).trans
    (body.map fun _ _ _ _ _ s => s.2.2.2.2.1)
  have svc := dev.guardedInterval hb call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (call.callerTables src.user)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have rolesL := SlotModel.FaultDispatch.RolesCut.span_roles body ent.state ent.covered
    (fun hit _ => ⟨hit.2.2.1,hit.2.2.2.1⟩) rolesK
  have back : Frame Inputs a.cpu.external (traceWith e sig b k).cpu.external :=
    fun q hq => (ent.frame q hq).symm
  have tabFr : Frame FsRun.TableBytes (traceWith e sig b k).cpu.external d.cpu.external :=
    fr.mono fun q hq => ⟨hq.records.input,hq.call i,tabS q hq⟩
  have tablesAD : Frame FsRun.TableBytes a.cpu.external d.cpu.external :=
    fun q hq => (tabFr q hq).trans (back q hq.records.input)
  have rolesAD : Frame RoleBytes a.cpu.external d.cpu.external := fun q hq =>
    (fr q ⟨.inl (role_workspace hq),SysTransition.GuardBytes.outside (.inr hq) i,roleS q hq⟩).trans
      (back q (.inl (role_workspace hq)))
  have kle : k ≤ k' := by
    have := pre.fold (fun t _ => k+1 ≤ t) (Nat.le_refl _) fun _ _ _ _ hle _ _ => Nat.le_succ_of_le hle
    omega
  have chL := FsRun.Channels.of_span chK ⟨k,kle,src.user.cpu.ready.slot.user.cpl⟩ ent.state
    ent.covered body (fun _ _ _ _ s => s.2.2.2.2.2) (FsRun.TableBytes.channels tablesAD)
    (fun v live => by
      have eq : FieldEq a d v lm.procStateOff := role_eq rolesAD v (by decide) (by decide)
      unfold FieldEq field at eq
      unfold Transport.live at live ⊢
      first | (rw [eq]; exact live) | (rw [← eq]; exact live)) rolesL
  have fixL := ProcessDescriptors.Fixed.of_spanC fixK ⟨k,kle,src.user.cpu.ready.slot.user.cpl⟩ ent.state
    ent.covered body (fun _ _ _ _ s => ⟨s.2.2.2.2.2,s.1.1.kernel⟩) (FsRun.TableBytes.channels tablesAD)
    (fun v live => by
      have eq : FieldEq a d v lm.procStateOff := role_eq rolesAD v (by decide) (by decide)
      unfold FieldEq field at eq
      unfold Transport.live at live ⊢
      first | (rw [eq]; exact live) | (rw [← eq]; exact live)) rolesL
  have rt : FsRun.RuntimeTables w d.cpu.external :=
    src.resources.tables.of_present tabFr sel.ready.present
  have driver : Frame RunService.DriverWord (traceWith e sig b (k+1)).cpu.external d.cpu.external := by
    intro q hq
    have inp := hq.input
    have rg := hq.range
    refine (fr q ⟨inp,?_,drvS q hq⟩).trans (call.call.frame q inp).symm
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  have start := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have mid := BootLayout.resourcePidSpan hb.1 start.1 start.2 pre
  have layout : Frame DwordCompare.Write.layoutByte a.cpu.external d.cpu.external := by
    intro q hq
    have rg := hq.bounds
    have inp : Inputs q := FsRun.Records.input ⟨by omega,by omega⟩
    refine (fr q ⟨inp,?_,?_⟩).trans (back q inp)
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold ExecRouteScratch ExecPreScratch Window
      omega
  have io := mid.1.keep layout fun q _ hq => path.backing q hq
  have dma : FlowCert.DmaBacked d.cpu.external := fun q hq => path.backing q (mid.2 q hq)
  have rbytes : Frame Assembly.Slice.ResourceBytes (traceWith e sig b k).cpu.external
      d.cpu.external := fr.mono fun q hq => ⟨hq.records.input,hq.call i,resS q hq⟩
  exact ⟨(pre.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ s =>
      ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans (body.map fun _ _ _ _ _ s => s.1),
    ⟨rolesL,⟨owner,chL⟩,rt.files,rt.balanced,rt.ends,tablesK.trans path.tables,sel.memory,
      svc.finish (driver.mono fun _ hp => .inl hp),fixL⟩,svc.registration,
    src.resources.keep rt ⟨io,dma⟩ rbytes,OutsideS.peers execRouteScratch_away src.peers fr⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
