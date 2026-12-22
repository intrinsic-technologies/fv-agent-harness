import Kernel.Proofs.NicAdminChdirReplay
import Kernel.Proofs.NicAdminChdirBody
import Kernel.Proofs.VisitChmodResolve
import Kernel.Proofs.FamilyPathsReturnFilter
import Kernel.Proofs.FamilyPathsRemoveFilterEffect
import Kernel.Proofs.VisitStatPathFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt EndAtCwd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ChdirCall ChdirBack ChdirReturned chdirStoreRam)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds inoId inoRefs inoNlink)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod (RowStep followLeafV)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l1 l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

abbrev ChdirStopF (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c => (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
    (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Frame FilterBytes h.cpu.external c.cpu.external

theorem followLeafM (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a) {z0 : View} {Q : View → Prop}
    (mt : Matches z0 (view a)) (proof : SysTransition.Driver.Framed.Safe.Proof n z0 Q) :
    Resume.PlanCost e sig (NetRun.DenialVisit.Leaf HistKept w e sig) n k a (fun l c =>
      Span e sig (SlotModel.KernelChecked w e sig) k a l c ∧ SegEnd w e sig base k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Kernel.Proofs.Registry.PC.Avoid.followOther (i := k)
    (NetRun.DenialVisit.Widen.input SysTransition.History.protectedInput) handler rd kc
    (FamilyFiles.fileLeaf proof) mt
  refine path.history.weaken ?_
  rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Kernel.Proofs.Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => FamilyFiles.leafHistory hit
  exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    RunGuardCold.Fresh.SegEnd.ofHistory hist rd post seg keep data,result⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem storeFilter (m : Ram) (i : Fin 16) {n o : Nat} (hn : n < 256) (hoo : o < 256) :
    Frame FilterBytes m (chdirStoreRam m i n o) := by
  have b1 := inodeAddr_bounds hn
  have b2 := inodeAddr_bounds hoo
  have := i.isLt
  refine (chdirStoreKeep_frame m i hn hoo).mono fun q hq => ?_
  have r : 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9c0 + 22 := hq
  unfold ChdirStoreKeep Window
  refine ⟨?_,?_,?_⟩ <;> omega

theorem chdirFailF (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c))
    (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) (view h).ram yP.ram)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : SysTransition.Driver.Framed.Safe.Proof n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] ≠ 0x4000000000000000 ∧
      u.ram = yP.ram ∧ u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (ChdirStopF w e sig b i l h) := by
  refine ⟨n,((followLeafM (k := l2) b (kernelHandler he) seg.ready seg.kernel mtP cert).map
    (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨seg.ready.world,.inl hit⟩).weaken ?_⟩
  rintro l3 d ⟨_,seg3,z,⟨u,ret,nb,uram,u15⟩,mtz⟩
  have res : PathResult (view h).regs (view h).ram z :=
    ⟨ret.pc,ret.sp,ret.bx,(ret.keep 15 (by decide) (by decide)).trans (u15.trans r15),
      by rw [ret.keep 0 (by decide) (by decide)]; exact nb,
      by rw [ret.ram,uram]; exact PathEffect.scratch fr⟩
  have out := res.actual mtz
  have f1 : Frame FilterBytes (view h).ram z.ram := by
    rw [ret.ram,uram]
    exact (PathEffectF.scratch fr).filter
  exact ⟨.inl (out.endAt (seg.trans seg3)),out.value,f1.trans (PathEffectF.inputs mtz.mem).filter⟩

theorem chdirSucceedF (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c)) {R : Ram} (eff : ChdirEffect i (view h).ram R)
    (fil : Frame FilterBytes (view h).ram R)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : SysTransition.Driver.Framed.Safe.Proof n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] = 0 ∧ u.ram = R ∧
      u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (ChdirStopF w e sig b i l h) := by
  refine ⟨n,((followLeafM (k := l2) b (kernelHandler he) seg.ready seg.kernel mtP cert).map
    (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨seg.ready.world,.inl hit⟩).weaken ?_⟩
  rintro l3 d ⟨_,seg3,z,⟨u,ret,u0,uram,u15⟩,mtz⟩
  have s := seg.trans seg3
  have zram : z.ram = R := ret.ram.trans uram
  have mz : Frame Inputs R (view d).ram := by
    rw [← zram]
    exact mtz.mem
  have cr (t : Nat) (ht : t < 32) : (view d).regs[t] = z.regs[t] := by rw [mtz.regs]
  have rd724 := Kernel.Proofs.Direct.ProcessRun.field_workspace i (off := 724) (n := 4) (by decide)
  have g : Inside Inputs (fieldAddr i 724) 4 :=
    ⟨rd724.1,rd724.2.1,fun q lo hi => (Or.inl (rd724.2.2 q lo hi) : Inputs q)⟩
  have cwdEq : memLoad d.cpu.external (fieldAddr i 724) 32 = memLoad R (fieldAddr i 724) 32 :=
    mz.load (n := 32) g
  have filD : Frame FilterBytes (view h).ram (view d).ram :=
    fil.trans (PathEffectF.inputs mz).filter
  refine ⟨.inr ⟨s.body,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,s.prior,s.mx,
    mtz.pc.trans ret.pc,(cr 4 (by decide)).trans ret.sp,(cr 3 (by decide)).trans ret.bx,
    (cr 15 (by decide)).trans ((ret.keep 15 (by decide) (by decide)).trans (u15.trans r15)),
    eff.keep.trans (mz.mono fun _ hq => hq.1),
    fun rt => (eff.tables rt).frame (mz.mono fun _ hp => FsRun.Records.input hp),
    FsRun.SameChannels.of_files (eff.files.trans
      (mz.mono fun _ hp => FsRun.Records.input (FsRun.records_of_files hp))),
    by rw [cwdEq]; exact eff.cwd⟩,?_,filD⟩
  rw [cr 0 (by decide),ret.keep 0 (by decide) (by decide),u0]
  decide

theorem chdirAfterF (he : EnvValid c6iMetalLayout e) (rth : FsRun.RuntimeTables w h.cpu.external)
    (entry : FamilyFiles.AllowedEntry i (view h)) (seg : SegEnd w e sig b l h l2 c)
    {y1 x1 yP : View} (call1 : ChdirCall (view h).regs (view h).ram y1)
    (mt1 : Matches y1 x1) (post : Resolve.Post x1 0x123fe40 0x204d4a yP)
    (mtP : Matches yP (view c)) (pr : Kernel.Proofs.Direct.Present yP.ram) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (ChdirStopF w e sig b i l h) := by
  have back : ChdirBack (view h).regs yP := chdirBackOf call1 mt1 entry.ret post
  have fr := chdirFrameHY call1 mt1 post
  have r15 : yP.regs[15] = (view h).regs[15] :=
    post.r15.trans (by rw [mt1.regs]; exact call1.keep 15 (by decide) (by decide))
  have bxr : yP.regs[3] = entryAddr i :=
    post.bx.trans (by rw [mt1.regs]; exact call1.bx.trans entry.proc)
  have r8 : x1.regs[8] = 0x123ff04 := by rw [mt1.regs]; exact call1.ino
  have rtY : FsRun.RuntimeTables w yP.ram := (PathEffect.scratch fr).tables rth
  have oldY : (memLoad yP.ram (fieldAddr i 724) 32).toNat < 256 := by
    rw [fr.load (n := 32) (chdirCwdInside i)]
    exact entry.cwd
  by_cases ok : yP.regs[0] = 0
  case neg =>
    exact chdirFailF he seg mtP fr r15 ((ChdirReplay.Framed.chdirErr back ok).weaken
      fun z ⟨u,hu,ur,um⟩ => ⟨u,hu,by rw [ur]; exact post.nonblocking,um,by rw [ur]⟩)
  have ino := (post.success ok).ino
  rw [r8] at ino
  rcases ino.symm with absent | small
  · exact chdirFailF he seg mtP fr r15 ((ChdirReplay.Framed.chdirNoEntS back ok absent).weaken
      fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  obtain ⟨nn,hino,hn⟩ : ∃ nn, memLoad yP.ram (0x123ff04#64) 32 = BitVec.ofNat 32 nn ∧
      nn < 256 :=
    ⟨_,ofNat_toNat32 _,small⟩
  by_cases dir : ((0xf000 : BitVec 32) &&& memLoad yP.ram (inodeAddr nn + 16#64) 32) = 0x4000
  case neg =>
    exact chdirFailF he seg mtP fr r15
      ((ChdirReplay.Framed.chdirNotDirS back ok hn hino dir).weaken
        fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  have perm := ChdirReplay.Framed.chdirToPermS back bxr ok hn hino dir
  by_cases yes : FsRun.Resolve.curSearch yP.ram nn (memLoad yP.ram (entryAddr i + 0x2bc) 32)
  case neg =>
    exact chdirFailF he seg mtP fr r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.chdirNoSearchS back hz.1 yes).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,by rw [v0]; decide,vm,v15.trans hz.2⟩)
  obtain ⟨o,ho,hoo⟩ : ∃ o, memLoad yP.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o ∧ o < 256 :=
    ⟨_,ofNat_toNat32 _,oldY⟩
  have effS : ChdirEffect i (view h).ram (chdirStoreRam yP.ram i nn o) :=
    ChdirEffect.store fr pr hn hoo
  have filS : Frame FilterBytes (view h).ram (chdirStoreRam yP.ram i nn o) :=
    (PathEffectF.scratch fr).filter.trans (storeFilter yP.ram i hn hoo)
  by_cases zero : o = 0
  · exact chdirSucceedF he seg mtP effS filS r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepZeroL back hz.1 yes hn ho hoo zero).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases used : inoId (chdirStoreRam yP.ram i nn o) o = 0
  · exact chdirSucceedF he seg mtP effS filS r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepUnusedL back hz.1 yes hn ho hoo zero used).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases held : inoRefs (chdirStoreRam yP.ram i nn o) o |||
      inoNlink (chdirStoreRam yP.ram i nn o) o = 0
  case neg =>
    exact chdirSucceedF he seg mtP effS filS r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepHeldL back hz.1 yes hn ho hoo zero used held).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  have rtS : FsRun.RuntimeTables w (chdirStoreRam yP.ram i nn o) := chdirStoreTables rtY pr hn hoo
  have lo := chdirFreeIndex rtS zero held
  have ch := chdirFreeChange lo hoo rtS.boot.fs
  have eff := effS.release ch hoo
  have fil := filS.trans (ch.effectF hoo ⟨by decide,by decide⟩).filter
  exact chdirSucceedF he seg mtP eff fil r15 (perm.bind fun z hz =>
    (ChdirReplay.Framed.ChdirLow.freeOldL back hz.1 yes hn ho hoo zero used held rtS.boot.fs
      (by decide)).weaken
      fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)

theorem chdirResolveS {rs : Regs} {m : Ram} {y1 : View} {a1 : PlatformState}
    (cl : ChdirCall rs m y1) (mt : Matches y1 (view a1)) (proc : rs[7] = entryAddr i)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a1)
    (ks : KernelState a1) (hm : restricted w a1.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a1
      (Resolve.CallResult w e sig k a1 0x123fe40 0x204d4a) := by
  have target : memLoad (view a1).ram 0x123fef8 64 = 0x204d4a := by
    have e1 : memLoad (view a1).ram 0x123fef8 64 = memLoad y1.ram 0x123fef8 64 :=
      mt.mem.load (by direct_bounds)
    rw [e1,cl.mem]
    exact chdirCallRam_call rs m
  refine Resolve.resolvePlanS handler inputs.ready ks hm (mt.pc.trans cl.pc)
    (by rw [mt.regs]; exact cl.sp) ⟨by decide,by decide⟩ target
    (by rw [mt.regs]; exact cl.proc.trans proc) ?_ inputs.layout inputs.tree inputs.back
    inputs.slot ?_ ?_ ?_ (by decide) inputs.cwd inputs.parents
  · rw [mt.regs,cl.path]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,cl.name]
    exact ⟨by decide,by decide⟩
  · rw [mt.regs,cl.name,cl.path]
    decide
  · constructor <;> simp only [mt.regs,cl.dir,cl.ino] <;> decide

theorem chdirFromCallF
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 16 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rth : FsRun.RuntimeTables w h.cpu.external) (hm : restricted w h.cpu.external)
    {c1 : PlatformState} (steps1 : Span e sig (SlotModel.KernelChecked w e sig) l h l1 c1)
    (seg1 : SegEnd w e sig b l h l1 c1) {y1 : View}
    (call1 : ChdirCall (view h).regs (view h).ram y1) (mt1 : Matches y1 (view c1)) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l1 c1 (ChdirStopF w e sig b i l h) := by
  have he := call.env
  have handler : KernelHandler w e sig := kernelHandler he
  have hw : valid w := seg1.ready.world
  have frame1 : Frame (fun p => Inputs p ∧ ¬ FamilyFiles.Scratch p) (view h).ram (view c1).ram := by
    refine Frame.trans ?_ (mt1.mem.mono fun _ hp => hp.1)
    rw [call1.mem]
    exact (chdirCallFrame _ _).mono fun p hp hx => hp.2 (Or.inl hx)
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps1 frame1
    seg1.ready
  have hm1 : restricted w c1.cpu.external :=
    steps1.fold (fun _ d => restricted w d.cpu.external) hm fun _ _ _ _ old _ hit =>
      old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨_,_,plan2⟩ := chdirResolveS (k := l1) call1 mt1 entry.proc handler inputs seg1.kernel hm1
  refine (RunGuardCold.Cost.bindVariable (S := ChdirStopF w e sig b i l h)
    ((pathTypedS b hw hm1 plan2).map (Q := RowStep w e sig b)
      fun _ _ _ _ _ hit => ⟨hw,.inr hit⟩) ?_).elim fun _ pl => ⟨_,pl⟩
  intro l2 c2 res
  have seg2 := FamilyFiles.resolveSegEnd b hw hm1 res
  obtain ⟨yP,post,mtP⟩ := res.result
  have pr : Kernel.Proofs.Direct.Present yP.ram := fun p hp => by
    rw [← mtP.mem p hp]
    exact res.ready.present p hp
  exact chdirAfterF he rth entry (seg1.trans seg2) call1 mt1 post mtP pr

theorem chdirBodyF
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 16 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (RowStep w e sig b) cost l h (fun t c =>
      (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame FilterBytes h.cpu.external c.cpu.external) := by
  have he := call.env
  have hw : valid w := rd.world
  have pc0 : (view h).pc = 0x204d20 := mt.pc.trans hd.pc
  have rth : FsRun.RuntimeTables w h.cpu.external := chdirEntryTables src ent fresh hd mt rd
  have first := followLeafV (sig := sig) (k := l) b (kernelHandler (sig := sig) he) rd kc
    (AvoidCert.atPc pc0 (ChdirReplay.Framed.chdirEnter (view h).regs (view h).flags
      (view h).ram entry.proc entry.sp entry.cap))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := ChdirStopF w e sig b i l h)
    (first.map (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨hw,.inl hit⟩) (by
    rintro l1 c1 ⟨steps1,seg1,y1,call1,mt1⟩
    exact chdirFromCallF src call pre ent hist fresh hd mt entry rth hm steps1 seg1 call1 mt1)
  exact ⟨_,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir
