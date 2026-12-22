import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.RunGuardAnswerExitKeep
import Kernel.Proofs.RunServiceCleanupExit
import Kernel.Proofs.RunServiceCleanupLogged
import Kernel.Proofs.NicAdminCleanupExit
import Kernel.Proofs.UserFaultExitPeers
import Kernel.Proofs.RoleLoaderCleanupKeep
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.ProcessRunExecService
import Kernel.Proofs.ScheduleRunWaitingFrame
import Kernel.Proofs.FlowCertAssemblyPeerState
import Kernel.Proofs.ProcessRunExitCosted
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr)
open Assembly.Slice (CheckedTick LaterUser)
open SlotModel.FaultDispatch (CleanupStep cleanupCost)
open SlotModel.ProcessRun (OrphanEntry exitStatus)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.SysTransition (IssuedCall AtSchedule PidStep OutsideCall)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

omit [Kernel.Proofs.NetworkConfig] in
theorem bindPositive {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {R S : Resume.Post}
    {cnt start : Nat} {x0 : PlatformState}
    (p : Resume.PlanCost e sig P cnt start x0 R)
    (next : ∀ {j y}, R j y → ∃ m, 0 < m ∧ Resume.PlanCost e sig P m j y S) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig P (cnt+m) start x0 S := by
  rcases RunGuardCold.Cost.choose p with closed | ⟨_,_,out,first⟩
  · exact ⟨1,Nat.one_pos,closed.bind fun f => f.elim⟩
  obtain ⟨m,pos,tail⟩ := next out
  exact ⟨m,pos,RunGuardCold.Cost.append first tail⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem atScheduleOf {v0 c0 : View} (sch : AtSchedule v0) (mt : Matches v0 c0) :
    AtSchedule c0 :=
  ⟨mt.pc.trans sch.pc,(congrArg (fun g => g[4]) mt.regs).trans sch.sp,
    (congrArg (fun g => g[7]) mt.regs).trans sch.tf,
    (mt.mem.load (wordInside (by decide) (by decide))).trans sch.ret⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ownsOf {m : Ram} {a : Fin 16}
    (hm : memLoad m 0x20d1f8 32 = (SlotModel.SysTransition.slotNum a).setWidth 32) :
    SlotModel.ProcessRun.ownsFp m a = true := by
  unfold SlotModel.ProcessRun.ownsFp
  rw [hm]
  clear hm
  revert a
  decide +kernel

namespace AtExit
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr}
variable (h : AtExit w e sig b j n i ip l d)
include h

theorem ownerWord :
    memLoad d.cpu.external 0x20d1f8 32 = memLoad (traceWith e sig b j).cpu.external 0x20d1f8 32 := by
  apply h.frame.load (n := 32)
  refine ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨⟨?_,?_⟩,(SlotModel.fpuOwner.2.2 p lo hi).input⟩
  · have tf := Direct.Schedule.procTF_nat i
    simp only [BitVec.reduceToNat] at lo hi
    unfold OutsideCall Direct.Schedule.OutsideTF Window
    omega
  · simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega

theorem owns (src : LaterUser w e sig b j (traceWith e sig b j) i) :
    SlotModel.ProcessRun.ownsFp d.cpu.external i = true :=
  ownsOf (h.ownerWord.trans src.peers.owned)

theorem held (u : Fin 16) (ne : u ≠ i) :
    Frame (SlotModel.Schedule.HeldBytes u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro p hp
  refine ⟨?_,hp.input⟩
  have diff : u.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have tfi := Direct.Schedule.procTF_nat i
  have tfu := Direct.Schedule.procTF_nat u
  have iu := u.isLt
  have ii := i.isLt
  unfold SlotModel.Schedule.HeldBytes BootPT.area Window at hp
  unfold OutsideCall Direct.Schedule.OutsideTF Window
  omega

theorem image (u : Fin 16) :
    Frame (FxState.Save.region u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro p hp
  have rb := FxState.Save.region_bounds u hp
  refine ⟨?_,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  have tf := Direct.Schedule.procTF_nat i
  have slot := FxState.slot_nat u
  have iu := u.isLt
  have ii := i.isLt
  unfold FxState.Save.region Window at hp
  unfold OutsideCall Direct.Schedule.OutsideTF Window
  omega

theorem controlWord (u : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad d.cpu.external (fieldAddr u off) 64 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr u off) 64 := by
  have area := Direct.ProcessRun.field_workspace u (off := off) (n := 8) (by omega)
  apply h.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro q lo hi
  have pt := Direct.Schedule.procTF_nat i
  have iu := u.isLt
  have ii := i.isLt
  rw [Direct.ProcessRun.field_nat u (by omega : off ≤ 912)] at lo hi
  refine ⟨⟨?_,?_⟩,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  · unfold OutsideCall Direct.Schedule.OutsideTF Window
    omega
  · unfold Window
    omega

theorem peerFrame (u : Fin 16) (ne : u ≠ i) :
    Assembly.Slice.PeerFrame u (traceWith e sig b j).cpu.external d.cpu.external :=
  ⟨h.held u ne,h.image u,h.controlWord u⟩

theorem peersAt (src : LaterUser w e sig b j (traceWith e sig b j) i) :
    ∀ v, v ≠ i → Transport.live KernelLinkMap.pinned d v →
      Assembly.Slice.PeerImage d.cpu.external v ∧ Assembly.Slice.PeerStatus d.cpu.external v := by
  intro v ne live
  have keep := h.peerFrame v ne
  obtain ⟨img,status⟩ := src.peers.peer v ne (keep.live live)
  exact ⟨img.carry keep,status.frame keep⟩

theorem driver :
    Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external := by
  intro p hp
  have inp := hp.input
  have rg := hp.range
  have tf := Direct.Schedule.procTF_nat i
  refine (h.frame p ⟨⟨?_,?_⟩,inp⟩).trans (h.issued.call.frame p inp).symm
  · unfold OutsideCall Direct.Schedule.OutsideTF Window
    omega
  · unfold Window
    omega

theorem service (hb : Booted pin w e b) (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j) (traceWith e sig b (j+1))
      (obsWith e sig b j)) :
    Assembly.Device w e sig b l d ∧ RunService.Registration e sig b l d ∧
      UserRun.TableFrame b d ∧ ∃ owner, Registry.ChannelState (traceWith e sig b) l owner := by
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,⟨owner,channels⟩,_⟩ :=
    SlotModel.ProcessRun.exec_interval h.issued hb src.user chk src.registered h.history
  have len := h.length
  exact ⟨svc.finish (h.driver.mono fun _ hp => .inl hp),svc.registration,tables,owner,
    ⟨⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,roles,channels⟩⟩

end AtExit

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y c z u f : PlatformState} {k n l jj t s r : Nat} {i : Fin 16} {ip : Addr}

theorem exitedResources (h : AtExit w e sig b k n i ip l y) (hb : Booted pin w e b)
    (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (out : OrphanEntry w e i 0x123fee0 0x201d6f y z)
    (path : Span e sig (CleanupStep w e sig) l y t z)
    (scan : Span e sig (Log.Step w e sig) t z s u)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
      u.cpu.external)
    (tail : Span e sig (Registry.PC.Journal.Step w e sig) s u r f)
    (fr : Frame Inputs u.cpu.external f.cpu.external) :
    Assembly.Slice.UserResources w f := by
  have res := h.resources hb src
  have scanK : Span e sig (SlotModel.KernelChecked w e sig) t z s u :=
    scan.map fun _ _ _ _ _ hit => hit.1.kernel
  have tailK : Span e sig (SlotModel.KernelChecked w e sig) s u r f :=
    tail.map fun _ _ _ _ _ hit => hit.1.kernel
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceCleanup hb.1 res.io res.dma path
  obtain ⟨io',dma'⟩ := SlotModel.Schedule.resourceKernel hb.1 io dma (scanK.trans tailK)
  have keep : RunGuardCold.CleanupKeep.Kept i y.cpu.external f.cpu.external :=
    (RunGuardCold.CleanupKeep.release exitStackBase out).trans
      (RunGuardCold.CleanupKeep.orphan mem fr)
  obtain ⟨root,cwd⟩ := RunGuardCold.CleanupKeep.transfer res.root res.cwd keep
    (FaultDispatch.exitLive out mem fr)
  refine ⟨RunGuardCold.CleanupTables.exitTables exitStackBase out scanK mem tailK fr res.tables,
    io',root,dma',cwd,fun v live => ?_⟩
  obtain ⟨ne,prior⟩ := (FaultDispatch.exitLive out mem fr v).mp live
  exact (res.brk v prior).frame (keep.mono fun _ hp => .inr ⟨v,ne,.inr hp⟩)

theorem exitedDevice (h : AtExit w e sig b k n i ip l y) (hb : Booted pin w e b)
    (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (rel : Span e sig (FaultDispatch.AvoidTrap.Step
      (ReleaseP (UsedAt (SlotModel.ProcessRun.releasedRam (view y) i 0x123fee0))) w e sig) l y jj c)
    (unmap : Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) jj c t z)
    (out : OrphanEntry w e i 0x123fee0 0x201d6f y z)
    (scan : Span e sig (Log.Step w e sig) t z s u)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
      u.cpu.external)
    (tail : Span e sig (Registry.PC.Journal.Step w e sig) s u r f)
    (fr : Frame Inputs u.cpu.external f.cpu.external) :
    Assembly.Device w e sig b r f ∧ RunService.Registration e sig b r f := by
  obtain ⟨dev,reg,_⟩ := h.service hb src log
  have relF : Span e sig (fun t0 a0 c0 o0 => CleanupStep w e sig t0 a0 c0 o0 ∧
      RunService.FlagSkip e sig t0 a0 c0 o0) l y jj c := by
    apply rel.map
    intro _ _ _ _ _ hit
    exact ⟨FaultDispatch.CleanupStep.trap hit.1.1.1,RunService.FlagSkip.ofBefore hit.1.2.2⟩
  have unmapF : Span e sig (fun t0 a0 c0 o0 => CleanupStep w e sig t0 a0 c0 o0 ∧
      RunService.FlagSkip e sig t0 a0 c0 o0) jj c t z := by
    apply unmap.map
    intro _ _ _ _ _ tick
    exact ⟨tick.kept.1,RunService.FlagSkip.ofBefore tick.beforeStore⟩
  have scanF : Span e sig (fun t0 a0 c0 o0 => SlotModel.KernelChecked w e sig t0 a0 c0 o0 ∧
      RunService.FlagSkip e sig t0 a0 c0 o0) t z s u := by
    apply scan.map
    intro _ _ _ _ _ hit
    exact ⟨hit.1.kernel,RunService.FlagSkip.ofSafe hit.1.safe⟩
  have tailF : Span e sig (fun t0 a0 c0 o0 => SlotModel.KernelChecked w e sig t0 a0 c0 o0 ∧
      RunService.FlagSkip e sig t0 a0 c0 o0) s u r f := by
    apply tail.map
    intro _ _ _ _ _ hit
    exact ⟨hit.1.kernel,RunService.FlagSkip.ofSafe hit.1.safe⟩
  exact Assembly.Device.exitCleanup dev hb h.covered reg exitStackBase (relF.trans unmapF) out
    scanF mem tailF fr

theorem exitedCommons (h : AtExit w e sig b k n i ip l y) (hb : Booted pin w e b)
    (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (rel : Span e sig (FaultDispatch.AvoidTrap.Step
      (ReleaseP (UsedAt (SlotModel.ProcessRun.releasedRam (view y) i 0x123fee0))) w e sig) l y jj c)
    (keepR : Retains y.cpu.external c.cpu.external)
    (othersR : ∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
      ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
        ramReadU32 y.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f))
    (sub : ∀ q, UsedAt c.cpu.external q →
      UsedAt (SlotModel.ProcessRun.releasedRam (view y) i 0x123fee0) q)
    (path : Span e sig (CleanupStep w e sig) l y t z)
    (unmap : Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) jj c t z)
    (out : OrphanEntry w e i 0x123fee0 0x201d6f y z)
    (scan : Span e sig (Log.Step w e sig) t z s u)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
      u.cpu.external)
    (tail : Span e sig (Registry.PC.Journal.Step w e sig) s u r f) (later : s < r)
    (fr : Frame Inputs u.cpu.external f.cpu.external) (keep : SlotModel.Kept z f)
    (ready : SlotModel.Ready w e f) (dev : Assembly.Device w e sig b r f)
    (dead : ¬ Transport.live KernelLinkMap.pinned f i) :
    Assembly.Commons w e sig b r f ∧ RunService.Registration e sig b r f ∧
      UserRun.Prior sig r f ∧ UserState.Image f.cpu.external := by
  obtain ⟨_,reg,tables,_,history⟩ := h.service hb src log
  obtain ⟨regF,prior,image,_,frame,memory⟩ :=
    RunGuardCold.exitKeep exitStackBase out path scan mem tail fr hb reg ready later keep
  have scanK : Span e sig (SlotModel.KernelChecked w e sig) t z s u :=
    scan.map fun _ _ _ _ _ hit => hit.1.kernel
  have tailK : Span e sig (SlotModel.KernelChecked w e sig) s u r f :=
    tail.map fun _ _ _ _ _ hit => hit.1.kernel
  have rt := RunGuardCold.CleanupTables.exitTables exitStackBase out scanK mem tailK fr
    (h.resources hb src).tables
  exact ⟨RunGuardCold.exitCommons history h.state h.covered rel
    (fun hit => hit.1.1.1.priv.1)
    (fun hit => FaultDispatch.AvoidTrap.Step.release sub hit) keepR unmap scan tail rt tables
    frame memory dev (ProcessDescriptors.Fixed.pidRegistry h.issued h.history src.user.system.fixed)
    othersR dead,regF,prior,image⟩

theorem exitedStop (h : AtExit w e sig b k n i ip l y) (hb : Booted pin w e b)
    (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (data : UserAccess.OrdinaryData y.cpu)
    (rel : Span e sig (FaultDispatch.AvoidTrap.Step
      (ReleaseP (UsedAt (SlotModel.ProcessRun.releasedRam (view y) i 0x123fee0))) w e sig) l y jj c)
    (keepR : Retains y.cpu.external c.cpu.external)
    (othersR : ∀ q : Fin 16, q ≠ i → ∀ f : Fin 32,
      ramReadU32 c.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f) =
        ramReadU32 y.cpu.external (Transport.fdAddr KernelLinkMap.pinned q f))
    (sub : ∀ q, UsedAt c.cpu.external q →
      UsedAt (SlotModel.ProcessRun.releasedRam (view y) i 0x123fee0) q)
    (path : Span e sig (CleanupStep w e sig) l y t z)
    (unmap : Span e sig (FaultDispatch.PrepCleanup.Tick w e sig) jj c t z)
    (out : OrphanEntry w e i 0x123fee0 0x201d6f y z)
    (scan : Span e sig (Log.Step w e sig) t z s u)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view y)))
      u.cpu.external)
    (tail : Span e sig (Registry.PC.Journal.Step w e sig) s u r f) (later : s < r)
    (fr : Frame Inputs u.cpu.external f.cpu.external) (keep : SlotModel.Kept z f)
    (dk : SlotModel.DataKept z f) (ready : SlotModel.Ready w e f) (kernel : KernelState f)
    (sch : ∃ v, AtSchedule v ∧ Matches v (view f))
    (edges : Span e sig (RunEdge w e sig) 0 b r f) (cov : CoveredPrefix e sig b r)
    (atF : traceWith e sig b r = f) (le : l ≤ r) :
    Assembly.Slice.ExitedStop w e sig b k i r f := by
  have len := h.length
  obtain ⟨dev,_⟩ := exitedDevice h hb src log rel unmap out scan mem tail fr
  obtain ⟨common,reg,prior,image⟩ :=
    exitedCommons h hb src log rel keepR othersR sub path unmap out scan mem tail later fr keep ready dev
      (fun live => ((FaultDispatch.exitLive out mem fr i).mp live).1 rfl)
  obtain ⟨v,atV,mv⟩ := sch
  refine ⟨⟨hb,cov,atF,edges,⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩,ready,
    .inl ⟨.inl rfl,kernel⟩,keep.root.trans out.root,
    RunGuardCold.exitRestoreRoot exitStackBase out (mem.trans fr),
    FaultDispatch.exitOwnerNone exitStackBase out mem fr (h.owns src),
    (fun _ no => nomatch no),out.machine.system.transfer keep.regs,image,?_,
    (out.data.trans dk).ordinary data,prior,(fun _ no => nomatch no),reg,common,
    exitedResources h hb src out path scan mem tail fr,
    FaultDispatch.exitPeers exitStackBase out mem fr (h.peersAt src)⟩,
    atScheduleOf atV mv,fun hl => ((FaultDispatch.exitLive out mem fr i).mp hl).1 rfl⟩
  rw [dk.debugctl]
  exact out.machine.off

end

end Kernel.Proofs.Direct.SlotModel.ProcessExit
