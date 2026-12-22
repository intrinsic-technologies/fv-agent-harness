import Kernel.Proofs.ProcessForkScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Direct.LoaderBoundary (PidBound)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall ForkNM ForkScratch trapWord)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessFiles (ForkFound ForkChecked ForkCopyFrom)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d0 : PlatformState} {k n l0 : Nat} {i : Fin 16} {ip : Addr}

theorem forkCopySource (entry : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (can : field (traceWith e sig b k) i lm.procCanForkOff ≠ 0)
    (space : ¬pidFull (traceWith e sig b k).cpu.external)
    (found : ForkFound w e sig b k i ip l0 d0) :
    Resume.PrefixPlan e sig (ForkChecked w e sig b i) l0 d0
      (fun t f => ∃ h x c, ForkCopyFrom w e sig b k i ip h x c t f) := by
  have p := entry.here
  have src := entry.src
  have hb := p.boot
  have hw := call.call.landed.world
  have he := call.env
  obtain ⟨h,x,y,⟨⟨k',a,pre,ent,hspan⟩,fa⟩,sspan,target,miss,mt,sel0,kd0,dd0,mx0⟩ := found
  have pid : Direct.LoaderBoundary.PidBound (traceWith e sig b k).cpu.external := by
    have same : memLoad (traceWith e sig b (k+1)).cpu.external 0x20d1f4 32 =
        memLoad (traceWith e sig b k).cpu.external 0x20d1f4 32 :=
      entry.log.frame.load (n := 32) ⟨by decide,by decide,fun q lo hi => by
        simp only [BitVec.reduceToNat] at lo hi
        left
        change 0x200000 ≤ q.toNat ∧ q.toNat < 0x1200000
        omega⟩
    have next := entry.pid.bound
    unfold Direct.LoaderBoundary.PidBound at next ⊢
    rw [same] at next
    exact next
  have eqx := fa.state
  subst eqx
  have globals := fork_call_globals fa.frame
  have fields := fork_call_fields fa.frame
  have liveK : Transport.live lm (traceWith e sig b k) i := .inl ent.origin.runnable
  have cwdEq : cwd (traceWith e sig b h).cpu.external i =
      cwd (traceWith e sig b k).cpu.external i := by
    apply fields.load
    unfold Inside Window
    rw [field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  have space' : ¬pidFull (traceWith e sig b h).cpu.external := by
    unfold pidFull
    rw [fork_counter fa.frame]
    exact space
  have res : ForkResources i (traceWith e sig b h).cpu.external :=
    ⟨pid.frame (globals.mono (by intro q hq; unfold Window at *; omega)),space',
      descriptors_stable (fields.mono (by intro q hq; unfold Window at *; omega))
        (Direct.FsRecovery.bounded_of_tables src.resources.tables.files i),
      by rw [cwdEq]; exact src.resources.cwd i liveK,
      src.resources.io.data.frame
        (globals.mono (by intro q hq; unfold Direct.UserMap.layoutArea Window at *; omega)),
      fa.entry.run,fa.entry.outer⟩
  have valid := fork_call_fx fa.frame src.peers.active.fx
  have rolesF : Frame RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b h).cpu.external := fa.frame.guards.mono fun _ hp => .inr hp
  have can' : memLoad (traceWith e sig b h).cpu.external (fieldAddr i 712) 32 ≠ 0 := by
    rw [rolesF.load (n := 32) (role_inside i (off := 712) (by decide) (by decide)),
      field_load (traceWith e sig b k) i (off := 712) (by decide)]
    intro z
    exact can (UInt32.toBitVec_inj.mp (z.trans rfl))
  have start := BootLayout.resourceIssued src.resources.io src.resources.dma call
  have mid := BootLayout.resourcePidSpan hw start.1 start.2 pre
  have scanned : Span e sig (FStep w e sig) k' a l0 d0 := hspan.trans sspan
  have dma0 : FlowCert.DmaBacked d0.cpu.external :=
    scanned.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) mid.2
      fun _ _ _ _ old edge s => RunService.replay_aperture edge s.altered.kernel.replays old
  have ok0 : FxState.ValidMXCSR d0.cpu.MXCSR := by rw [mx0]; exact fa.conditions.mxcsr
  obtain ⟨n1,_,prep⟩ :=
    Kernel.Proofs.ForkPrep.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.prepParkTypedL (l := l0) (s := traceWith e sig b) (j := h) he sel0 dma0
    ok0 target miss mt fa.roles (ForkEntry.live fa.entry) can' res valid
  apply (prep.toPrefix.map (Q := ForkChecked w e sig b i)
    (fun _ _ _ _ edge g => ⟨.inr (.inl g.1),(g.1.forget.park he hw edge b).1.1.kernel,g.2⟩)).weaken
  rintro t f ⟨_,pspan,c,diff,big,free,selF,kF,dF,mxF,dmaF,copy,fres,frF⟩
  have bodyF : Span e sig (RunGuardCold.ParkTick w e sig b) k' a t f :=
    (scanned.map fun _ _ _ _ _ g => FStep.park hw g).trans
      (pspan.map fun _ _ _ _ edge g => g.park he hw edge b)
  have checkedF : Span e sig (CheckedTick w e sig b) (k+1) (traceWith e sig b (k+1)) t f :=
    (pre.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
      ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans (bodyF.map fun _ _ _ _ _ g => g.1)
  have restrictedOf : ∀ {u z}, Span e sig (CheckedTick w e sig b) (k+1)
      (traceWith e sig b (k+1)) u z → restricted w z.cpu.external := fun path =>
    (p.inv.1.trans (path.map fun _ _ _ _ _ hit => hit.1.step)).fold
      (fun _ z => restricted w z.cpu.external) (boot_restricted hb)
      fun _ _ _ _ prev _ hit => prev.frame (hit.frame.mono fun _ hp => .inr (.inr hp))
  have memF := restrictedOf checkedF
  have toD0 : Frame (fun q => Inputs q ∧ ¬ ForkScratch i q) (traceWith e sig b h).cpu.external
      d0.cpu.external := fun q hq =>
    (mt.mem q hq.1).trans (by
      rw [target.ram]
      exact fork_stack_frame _ _ q fun hw => hq.2 (.inl (by unfold Window at *; omega)))
  have toF : Frame (fun q => Inputs q ∧ ¬ ForkScratch i q) (traceWith e sig b h).cpu.external
      f.cpu.external := fun q hq =>
    (frF q ⟨hq.1,fun hs => hs.elim (fun hw => hq.2 (.inl (by unfold Window at *; omega)))
      fun hr => hq.2 (.inr hr)⟩).trans (toD0 q hq)
  have userF : Frame (ForkNM i) (traceWith e sig b k).cpu.external f.cpu.external :=
    fun q hq => (toF q ⟨hq.1,hq.2.2⟩).trans (fa.frame q ⟨hq.2.1,hq.1⟩)
  have savedF : ∀ t, t < 22 → WordAt f.cpu.external (cell (procTF i) t)
      (trapWord (view (traceWith e sig b (k+1))).regs t) := by
    intro u hu
    apply (fa.words u hu).frame toF
    intro q hq
    have tf := procTF_nat i
    have atT : (cell (procTF i) u).toNat = (procTF i).toNat + 8*u :=
      addr_sum _ _ (by omega)
    have at2 : (cell (procTF i) u + BitVec.ofNat 64 q).toNat =
        (cell (procTF i) u).toNat + q := addr_sum _ _ (by omega)
    have := i.isLt
    refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
    rintro (hs | hr)
    · unfold Window at hs
      omega
    · have := SysTransition.region_nat i hr
      omega
  exact ⟨h,_,c,⟨⟨k',a,pre,ent,hspan⟩,fa⟩,⟨l0,d0,sspan,pspan⟩,userF,diff,big,free,
    selF,kd0.trans kF,dd0.trans dF,mxF.trans mx0,dmaF,memF,copy,fres,savedF⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
