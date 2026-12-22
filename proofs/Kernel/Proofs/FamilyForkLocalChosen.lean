import Kernel.Proofs.FamilyForkLocalPrep
import Kernel.Proofs.FamilyForkHandoff
import Kernel.Proofs.FamilyForkCopySavedWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Direct.LoaderBoundary (PidBound)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry OutsideCall
  ForkNM ForkScratch trapWord OutsideFork)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (PendingKept)
open Assembly.Slice (CheckedTick StrongTick StrongCosted UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k n : Nat} {i : Fin 16} {ip : Addr}

def ForkRunL (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) : Check := fun t a d o =>
  ForkPreL w e sig t a d o ∨ PrepL w e sig i t a d o ∨
    ∃ c, c ≠ 0 ∧ i ≠ 0 ∧ CopyTameTick w e sig b i c t a d o

def ForkOutcomeL (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (i : Fin 16) (ip : Addr) (l : Nat) (d : PlatformState) : Prop :=
  (RunGuardCold.AnswerReady w e sig b (UserResources w) i 0xfffffffffffffff5 l d ∧
    PendingKept i (traceWith e sig b k).cpu.external d.cpu.external ∧
    Frame (OutsideFork i) (traceWith e sig b k).cpu.external d.cpu.external) ∨
  (RunGuardCold.AnswerReady w e sig b (UserResources w) i Direct.UserImage.noMem l d ∧
    PendingKept i (traceWith e sig b k).cpu.external d.cpu.external ∧
    Frame (ForkNM i) (traceWith e sig b k).cpu.external d.cpu.external) ∨
  CopyHandoffWithTrapWords w e sig b k i ip l d

theorem forkChosenLocal (p : Assembly.Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : Assembly.Slice.LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (call : IssuedCall w e sig b k i n ip)
    (nr : regRax (traceWith e sig b k).cpu = 22)
    (can : field (traceWith e sig b k) i lm.procCanForkOff ≠ 0)
    (space : ¬pidFull (traceWith e sig b k).cpu.external)
    (pid : PidBound (traceWith e sig b k).cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ForkRunL w e sig b i) cost (k+1)
      (traceWith e sig b (k+1)) (ForkOutcomeL w e sig b k i ip) := by
  have hb := p.boot
  have hw := call.call.landed.world
  have he := call.env
  obtain ⟨c0,pos0,scan⟩ := forkScanLocal p src log call nr can space
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable
    (scan.map (Q := ForkRunL w e sig b i) fun _ _ _ _ _ g => .inl g)
    (S := ForkOutcomeL w e sig b k i ip) (by
    rintro l0 d0 (⟨ready,pend,fex⟩ | ⟨k',a,h,x,y,pre,ent,hspan,fa,sspan,target,miss,mt,sel0,kd0,dd0,mx0⟩)
    · exact ⟨0,.here (.inl ⟨ready,pend,fex⟩)⟩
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
    obtain ⟨n1,_,prep⟩ := prepParkTypedL (l := l0) (s := traceWith e sig b) (j := h) he sel0 dma0
      ok0 target miss mt fa.roles (ForkEntry.live fa.entry) can' res valid
    obtain ⟨m1,tot1⟩ := RunGuardCold.Cost.bindVariable
      (prep.map (Q := ForkRunL w e sig b i) fun _ _ _ _ _ g => .inr (.inl g))
      (S := ForkOutcomeL w e sig b k i ip) (by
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
      by_cases ok : Direct.UserImage.acceptable (copyRam f.cpu.external) i c
      · have savedF : ∀ t, t < 22 → WordAt f.cpu.external (cell (procTF i) t)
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
        exact ⟨0,.here (.inr (.inr ⟨k',a,h,_,l0,d0,pre,ent,hspan,fa,sspan,pspan,userF,c,diff,big,
          free,selF,kd0.trans kF,dd0.trans dF,mxF.trans mx0,dmaF,memF,copy,fres,ok,savedF⟩))⟩
      have dz : c ≠ 0 := fun eq => by rw [eq] at big; exact absurd big (by decide)
      obtain ⟨n2,big2,rej⟩ := rejectTame (k := t) (model := b) he selF dmaF copy fa.entry.bx
        fa.entry.r15 fres.ret fres.run dz memF ok
      have pn : i ≠ 0 := forker_ne_zero ent.origin.roles (.inl ent.origin.runnable) can
      refine ⟨n2,(rej.map (Q := ForkRunL w e sig b i)
        fun _ _ _ _ _ g => .inr (.inr ⟨c,dz,pn,g⟩)).weaken ?_⟩
      rintro l d ⟨cspan,lo,_,sel,dma,_,dd,atS,live⟩
      obtain ⟨mem,toM,fromM⟩ := noMemCopyFrame live ok
      have ra := SysTransition.rax_nat i
      have store : Frame (OutsideCall i) mem
          (memStore mem (SysTransition.raxCell i) Direct.UserImage.noMem) := by
        refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
        intro q hq lo hi
        apply hq.1
        unfold Window
        rw [procTF_nat]
        omega
      have toMem : Frame (fun q => Inputs q ∧ ¬ ForkScratch i q) (traceWith e sig b h).cpu.external
          mem := fun q hq =>
        (toM q ⟨hq.1,fun hw => hq.2 (.inl (by unfold Window at *; omega))⟩).trans (toF q hq)
      have fr : Frame (ForkNM i) (traceWith e sig b k).cpu.external d.cpu.external :=
        fun q hq => ((fromM q hq.1).trans (store q hq.2.1)).trans
          ((toMem q ⟨hq.1,hq.2.2⟩).trans (fa.frame q ⟨hq.2.1,hq.1⟩))
      have saved : ∀ t, t < 22 → WordAt mem (cell (procTF i) t)
          (trapWord (view (traceWith e sig b (k+1))).regs t) := by
        intro u hu
        apply (fa.words u hu).frame toMem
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
      have words := (SysTransition.answer_write saved Direct.UserImage.noMem).transfer fromM
      have fx : FxState.ValidSlot d.cpu.external i := by
        apply copy.valid.frame
        intro q hq
        have r := SysTransition.region_nat i hq
        have inp : Inputs q := Workspace.input (.inl ⟨by have := i.isLt; omega,by omega⟩)
        refine (fromM q inp).trans ((store q ?_).trans (toM q ⟨inp,?_⟩))
        · unfold OutsideCall OutsideTF Window
          rw [procTF_nat]
          omega
        · unfold Window
          omega
      have prior : UserRun.Prior sig l d := by
        have hit := cspan.fold (fun u z => u = t ∨ UserRun.Prior sig u z) (.inl rfl)
          fun _ _ _ _ _ _ g => .inr (SlotModel.HighCert.KernelSecure.prior ⟨g.1.1.1,g.1.1.2.1.1.1⟩)
        rcases hit with eq | pr
        · omega
        · exact pr
      have mxD : FxState.ValidMXCSR d.cpu.MXCSR := by
        have keep := cspan.fold (fun _ z => FxState.ValidMXCSR f.cpu.MXCSR →
            FxState.ValidMXCSR z.cpu.MXCSR) id
          fun _ _ _ _ prev _ g okF => by
            have v := prev okF
            first
            | (rw [g.1.1.2.2.2]; exact v)
            | (rw [← g.1.1.2.2.2]; exact v)
        apply keep
        rw [mxF,mx0]
        exact fa.conditions.mxcsr
      have descAD : UserRun.TableFrame a d := by
        have one := (scanned.fold (fun _ z => UserRun.TableFrame a z) (Frame.refl _)
          fun _ _ _ _ prev edge g => prev.trans
            (UserRun.TableFrame.block (.snoc (.zero _ _) edge g.altered.kernel)))
        have two := pspan.fold (fun _ z => UserRun.TableFrame a z) one
          fun _ _ _ _ prev edge g => prev.trans (by
            rcases g with g | g
            · exact UserRun.TableFrame.block (.snoc (.zero _ _) edge g.altered.kernel)
            · exact g.1.1.descriptors)
        exact cspan.fold (fun _ z => UserRun.TableFrame a z) two
          fun _ _ _ _ prev _ g => prev.trans (SlotModel.HighCert.KernelTrace.descriptors g.1.1.1)
      have body : Span e sig (RunGuardCold.ParkTick w e sig b) k' a l d :=
        bodyF.trans (cspan.map fun _ _ _ _ _ g => CopyTameTick.park hw g)
      have kle : k+1 ≤ k' := spanLe pre
      have tle : k' ≤ t := spanLe bodyF
      have data : UserAccess.OrdinaryData d.cpu :=
        ((dd0.trans dF).trans dd).ordinary fa.ordinary
      obtain ⟨ready,pend⟩ := noMemReady (cost := 1) p src log call pre ent body (by decide)
        (by omega) fr sel data atS words fx prior mxD dma descAD
      exact .inr (.inl ⟨ready,pend,fr⟩))
    exact ⟨n1+m1,tot1⟩)
  exact ⟨c0+m,by omega,total⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
