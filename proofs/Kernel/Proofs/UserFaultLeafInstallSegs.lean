import Kernel.Proofs.UserFaultLeafInstallCurrent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
set_option autoImplicit false
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.Schedule.ret_block
end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
open Kernel.Proofs.Direct.Schedule (StartDetail BaseAt BaseSite withBase null_base)
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadTarget InstallBytes Locals AtRestore PublishBytes
  publish_frame publish_owner)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c d : PlatformState} {o : StepObs} {base : PlatformState} {v : Fin 16}
  {fs : Addr} {c0 : PlatformState}

theorem installMx {n : Nat} {x : View} {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : RunGuardCold.ParkInstallCert n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) n k b (fun _ c =>
      InstallKeep w e b c ∧ DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  apply (RunGuardCold.followInstall (k := k) (sig := sig) he h back seg proof mt).weaken
  rintro _ c ⟨hc,bc,sc,keep,data,cache,mx,y,q,my⟩
  exact ⟨⟨hc,bc,sc,cache,keep,data.debugctl⟩,data,mx,y,q,my⟩

theorem segCallPhys (he : EnvValid c6iMetalLayout e) (r : SurvivorRooted w e v b c)
    (fsw : memLoad c.cpu.external (fieldAddr v 736) 64 = fs) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 3 k c (fun _ d => InSegs w e v fs c d ∧
      DataKept c d ∧ d.cpu.RIP = 0x2074fc ∧ d.cpu.GPR[0] = 0 ∧ d.cpu.MXCSR = c.cpu.MXCSR) := by
  have cert := RunGuardCold.parkNarrow (RunGuardCold.ScanLog.Checked.SlotModel.Schedule.segments_call
    (x := view c) r.pc r.sp r.saved fsw)
  refine (installMx (k := k) (sig := sig) he r.ctx.ready r.ctx.back r.ctx.segments cert
    (.refl _)).bind (m := 1) ?_
  rintro j a ⟨ka,da,mxa,y,call,ma⟩
  have regs : a.cpu.GPR = y.regs := ma.regs
  have inA : InSegs w e v fs c a := by
    have stack : Inside Inputs 0x123ff18 8 := by direct_bounds
    refine ⟨ka,(call.frame.mono fun _ hp => hp.2.1).trans (ma.ordinary.mem.mono fun _ hp => hp.1),
      by rw [regs]; exact call.sp,regs ▸ call.saved,
      (ma.ordinary.mem.load (n := 64) stack).trans call.word,by rw [regs]; exact call.src⟩
  have pcA : a.cpu.RIP = 0x2074fa := ma.pc.trans call.pc
  have cert2 := RunGuardCold.parkNarrow
    (RunGuardCold.ScanLog.Checked.SlotModel.Schedule.zero_ax (x := view a) pcA)
  apply (installMx (k := j) (sig := sig) he ka.ready ka.back ka.segments cert2 (.refl _)).weaken
  rintro _ d ⟨kd,dd,mxd,z,⟨zp,zax,zregs,zram⟩,mz⟩
  have regsD : d.cpu.GPR = z.regs := mz.regs
  have frD : Frame Inputs a.cpu.external d.cpu.external := by
    have m := mz.ordinary.mem
    rw [zram] at m
    exact m
  refine ⟨inA.step kd frD ?_,da.trans dd,mz.pc.trans zp,by rw [regsD]; exact zax,mxd.trans mxa⟩
  rw [regsD]
  exact zregs.mono (by decide)

theorem nullsPhys (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (data : UserInstr.Segments b.cpu) (pc : b.cpu.RIP = 0x2074fc) (ax : b.cpu.GPR[0] = 0) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 4 k b (fun _ c => InstallKeep w e b c ∧
      Frame Inputs b.cpu.external c.cpu.external ∧ c.cpu.GPR = b.cpu.GPR ∧
      c.cpu.RIP = 0x207504 ∧ c.cpu.DS = mkNullSeg false ∧ c.cpu.ES = mkNullSeg false ∧
      c.cpu.FS = mkNullSeg true ∧ c.cpu.GS = mkNullSeg true ∧ UserInstr.Segments c.cpu ∧
      c.cpu.MXCSR = b.cpu.MXCSR) := by
  refine ((nullTrapPhys (k := k) (sig := sig) he h back seg data
    (d := .ds) pc ax)).bind (m := 3) ?_
  rintro j x ⟨p,pds,_,_,_,sx,pm⟩
  refine ((nullTrapPhys (k := j) (sig := sig) he p.ready p.back p.segments sx
    (d := .es) (by rw [p.pc,pc]; rfl) (by rw [p.regs,ax]))).bind (m := 2) ?_
  rintro l y ⟨q,qds,qes,_,_,sy,qm⟩
  refine ((nullTrapPhys (k := l) (sig := sig) he q.ready q.back q.segments sy
    (d := .fs) (by rw [q.pc,p.pc,pc]; rfl) (by rw [q.regs,p.regs,ax]))).bind (m := 1) ?_
  rintro n z ⟨t,tds,tes,tfs,_,sz,tm⟩
  apply ((nullTrapPhys (k := n) (sig := sig) he t.ready t.back t.segments sz
    (d := .gs) (by rw [t.pc,q.pc,p.pc,pc]; rfl) (by rw [t.regs,q.regs,p.regs,ax]))).weaken
  rintro _ c ⟨u,uds,ues,ufs,ugs,sc,um⟩
  refine ⟨((p.keep.trans q.keep).trans t.keep).trans u.keep,
    (((p.stable.trans q.stable).trans t.stable).trans u.stable).mono
      fun _ hp => Inputs.stable h.world hp,
    by rw [u.regs,t.regs,q.regs,p.regs],by rw [u.pc,t.pc,q.pc,p.pc,pc]; rfl,
    uds.trans (tds.trans (qds.trans pds)),ues.trans (tes.trans qes),ufs.trans tfs,ugs,sc,
    um.trans (tm.trans (qm.trans pm))⟩

theorem basesPhys (he : EnvValid c6iMetalLayout e) (k0 : InstallKeep w e c0 b)
    (data : UserInstr.Segments b.cpu) (ord : UserAccess.OrdinaryData b.cpu)
    (pc : b.cpu.RIP = 0x207504) (fsNull : b.cpu.FS = mkNullSeg true)
    (gsNull : b.cpu.GS = mkNullSeg true) (low : b.cpu.GPR[7].toNat < 2^47) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 9 k b (fun _ c => InstallKeep w e b c ∧
      Frame Inputs b.cpu.external c.cpu.external ∧ KeepsRegs [0,1,2] b.cpu.GPR c.cpu.GPR ∧
      c.cpu.RIP = 0x20751f ∧ Get_Segment_Base c.cpu.FS = .ok b.cpu.GPR[7] ∧
      Get_Segment_Base c.cpu.GS = .ok 0 ∧ UserInstr.Segments c.cpu ∧ UserAccess.OrdinaryData c.cpu ∧
      c.cpu.MXCSR = b.cpu.MXCSR) := by
  have certA := RunGuardCold.parkNarrow
    (RunGuardCold.ScanLog.Checked.SlotModel.Schedule.fs_args (x := view b) pc)
  refine (installMx (k := k) (sig := sig) he k0.ready k0.back k0.segments certA
    (.refl _)).bind (m := 5) ?_
  rintro j a ⟨ka,da,mxa,y,args,ma⟩
  have locA : BaseAt a false b.cpu.GPR[7] := args.at_site (.fs _) low ma.ordinary
  have frA : Frame Inputs b.cpu.external a.cpu.external := by
    have m := ma.ordinary.mem
    rw [args.mem] at m
    exact m
  have regsA : KeepsRegs [0,1,2] b.cpu.GPR a.cpu.GPR := by
    rw [show a.cpu.GPR = y.regs from ma.regs]; exact args.keep
  refine ((baseTrapPhys (k := j) (sig := sig) he ka.ready ka.back ka.segments
    (da.segments data) (da.ordinary ord) locA (da.fs.trans fsNull))).bind (m := 4) ?_
  rintro l x ⟨p,_,_,pfs,pgs,segX,ordX,mxp⟩
  have pcX : x.cpu.RIP = 0x207514 := by rw [p.pc,show a.cpu.RIP = y.pc from ma.pc,args.pc]; rfl
  have certB := RunGuardCold.parkNarrow
    (RunGuardCold.ScanLog.Checked.SlotModel.Schedule.gs_args (x := view x) pcX)
  refine (installMx (k := l) (sig := sig) he p.ready p.back p.segments certB
    (.refl _)).bind (m := 1) ?_
  rintro n z ⟨kz,dz,mxz,y',args',mz⟩
  have locZ : BaseAt z true 0 := args'.at_site .gs (by decide) mz.ordinary
  have frZ : Frame Inputs x.cpu.external z.cpu.external := by
    have m := mz.ordinary.mem
    rw [args'.mem] at m
    exact m
  have gsX : x.cpu.GS = mkNullSeg true := pgs.trans (da.gs.trans gsNull)
  apply ((baseTrapPhys (k := n) (sig := sig) he kz.ready kz.back kz.segments
    (dz.segments segX) (dz.ordinary ordX) locZ (dz.gs.trans gsX))).weaken
  rintro _ c ⟨q,_,_,qfs,qgs,segC,ordC,mxq⟩
  have r1 : KeepsRegs [0,1,2] b.cpu.GPR x.cpu.GPR := by rw [p.regs]; exact regsA
  have r2 : KeepsRegs [0,1,2] x.cpu.GPR z.cpu.GPR := by
    rw [show z.cpu.GPR = y'.regs from mz.regs]; exact args'.keep
  have eqFS : c.cpu.FS = withBase (mkNullSeg true) b.cpu.GPR[7] := by
    have h1 : c.cpu.FS = z.cpu.FS := qfs
    have h2 : x.cpu.FS = withBase a.cpu.FS b.cpu.GPR[7] := pfs
    rw [h1,dz.fs,h2,da.fs,fsNull]
  have eqGS : c.cpu.GS = withBase (mkNullSeg true) 0 := by
    have h1 : c.cpu.GS = withBase z.cpu.GS 0 := qgs
    rw [h1,dz.gs,gsX]
  refine ⟨((ka.trans p.keep).trans kz).trans q.keep,
    frA.trans ((p.stable.mono fun _ hp => Inputs.stable p.ready.world hp).trans
      (frZ.trans (q.stable.mono fun _ hp => Inputs.stable q.ready.world hp))),
    by rw [q.regs]; exact r1.trans r2,by rw [q.pc,show z.cpu.RIP = y'.pc from mz.pc,args'.pc]; rfl,
    by rw [eqFS]; exact null_base _,by rw [eqGS]; exact null_base _,segC,ordC,
    mxq.trans (mxz.trans (mxp.trans mxa))⟩

theorem retCurrentPhys (he : EnvValid c6iMetalLayout e) (k0 : InstallKeep w e c0 b)
    (pc : b.cpu.RIP = 0x20751f) (sp : b.cpu.GPR[4] = 0x123ff18)
    (word : memLoad b.cpu.external 0x123ff18 64 = 0x201fba) (saved : Locals v b.cpu.GPR)
    (owned : Schedule.owner b.cpu.external = (slotNum v).setWidth 32) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 2 k b (fun _ c => InstallKeep w e b c ∧
      DataKept b c ∧ Frame PublishBytes b.cpu.external c.cpu.external ∧
      AtRestore v c.cpu.external (view c) ∧ c.cpu.MXCSR = b.cpu.MXCSR) := by
  have stack : Inside Inputs b.cpu.GPR[4] 8 := by rw [sp]; direct_bounds
  have rd : memLoad b.cpu.external b.cpu.GPR[4] 64 = 0x201fba := by rw [sp]; exact word
  have cert := RunGuardCold.parkNarrow (RunGuardCold.ScanLog.Checked.Schedule.ret_block (x := view b)
    (RunGuardCold.ScanLog.stamp _ _ (Registry.PC.Mx.mark _ _ Direct.Schedule.ip20751f rfl
      Registry.PC.Mx.unchanged) rfl) pc stack rd (by decide))
  refine (installMx (k := k) (sig := sig) he k0.ready k0.back k0.segments cert
    (.refl _)).bind (m := 1) ?_
  rintro j a ⟨ka,da,mxa,y,back,ma⟩
  have regs : a.cpu.GPR = y.regs := ma.regs
  have frA : Frame Inputs b.cpu.external a.cpu.external := by
    have m := ma.ordinary.mem
    rw [back.ram] at m
    exact m
  have pcA : a.cpu.RIP = 0x201fba := (show a.cpu.RIP = y.pc from ma.pc).trans back.pc
  have spA : a.cpu.GPR[4] = 0x123ff20 := by
    rw [regs,back.sp]; simp only [view] at sp ⊢; rw [sp]; decide
  have savedA : Locals v a.cpu.GPR := regs ▸ saved.afterRet back.keep
  have ownedA : Schedule.owner a.cpu.external = (slotNum v).setWidth 32 := by
    unfold Schedule.owner
    rw [frA.load (n := 32) (SlotModel.fpuOwner.mono fun _ hp => hp.input)]
    exact owned
  apply (currentPhys (k := j) (sig := sig) he ka.ready ka.back ka.segments pcA spA savedA
    ownedA).weaken
  rintro _ c ⟨kc,dc,mxc,z,rest,mz⟩
  exact ⟨ka.trans kc,da.trans dc,(frA.mono fun _ hp => hp.1).trans (publish_frame rest mz.ordinary),
    AtRestore.matched rest mz.ordinary,mxc.trans mxa⟩

theorem segsPhys {b0 : PlatformState} (he : EnvValid c6iMetalLayout e)
    (r : SurvivorRooted w e v b0 c) (dst : LoadTarget v fs b0.cpu.external) :
    Resume.PlanCost e sig (RunGuardCold.FaultInstallTick w e sig) 18 k c (fun _ f => FaultLoaded w e v fs b0 f ∧
      InstallKeep w e c f ∧ f.cpu.MXCSR = c.cpu.MXCSR) := by
  have fsw : memLoad c.cpu.external (fieldAddr v 736) 64 = fs :=
    (r.frame.load (n := 64) ((InstallBytes.field v (off := 736) (len := 8) (by decide)).mono
      fun _ hp => hp)).trans dst.fs
  refine (segCallPhys (k := k) (sig := sig) he r fsw).bind (m := 15) ?_
  rintro j a ⟨inA,dA,pcA,axA,mxA⟩
  refine (nullsPhys (k := j) (sig := sig) he inA.keep.ready inA.keep.back inA.keep.segments
    (dA.segments r.ctx.data) pcA axA).bind (m := 11) ?_
  rintro l x ⟨kx,frx,regsx,pcx,dsx,esx,fsx,gsx,segx,mxX⟩
  have inX := inA.step kx frx (by rw [regsx]; exact .refl _ _)
  refine (basesPhys (k := l) (sig := sig) he inX.keep segx (nullOrdinary dsx esx fsx gsx) pcx
    fsx gsx (by rw [inX.arg]; exact dst.low)).bind (m := 2) ?_
  rintro n y ⟨ky,fry,regsy,pcy,fsy,gsy,segy,ordy,mxY⟩
  have inY := inX.step ky fry regsy
  have ownY : Schedule.owner y.cpu.external = (slotNum v).setWidth 32 := by
    unfold Schedule.owner
    rw [inY.frame.load (n := 32) publish_owner]
    exact r.owned
  apply (retCurrentPhys (k := n) (sig := sig) he inY.keep pcy inY.sp inY.word inY.saved ownY).weaken
  rintro _ f ⟨kf,df,frf,rest,mxF⟩
  have total := inY.keep.trans kf
  have pub : Frame PublishBytes c.cpu.external f.cpu.external := inY.frame.trans frf
  refine ⟨⟨r.ctx.reseg total.ready total.back total.kept total.debugctl
      (total.caches.cs r.ctx.cs) (total.caches.stack r.ctx.ss) (df.segments segy) (publish_tables pub),
    rest,total.kept.root.trans r.root,r.frame.trans (pub.mono fun _ hp => hp.1),?_,?_,df.ordinary ordy⟩,
    total,mxF.trans (mxY.trans (mxX.trans mxA))⟩
  · rw [df.fs,fsy,inX.arg]
  · rw [df.gs]; exact gsy

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
