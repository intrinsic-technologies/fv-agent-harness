import Kernel.Proofs.ChildCreatePeerPaths
import Kernel.Proofs.ProcessSwitchOpen

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd EndAt EndAtCwd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ChdirCall ChdirBack ChdirReturned chdirStoreRam)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds inoId inoRefs inoNlink)
open Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod (RowStep followLeafV)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l l1 l2 n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

abbrev ChildChdirStop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c => (EndAt w e sig b l h t c ∨ EndAtCwd w e sig b i l h t c) ∧
    (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Frame Registry.fileBytes h.cpu.external c.cpu.external

private theorem childChdirFail (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c))
    (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) (view h).ram yP.ram)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : SysTransition.Driver.Framed.Safe.Proof n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] ≠ 0x4000000000000000 ∧
      u.ram = yP.ram ∧ u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (ChildChdirStop w e sig b i l h) := by
  refine ⟨n,((followLeafM (k := l2) b (kernelHandler he) seg.ready seg.kernel mtP cert).map
    (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨seg.ready.world,.inl hit⟩).weaken ?_⟩
  rintro l3 d ⟨_,seg3,z,⟨u,ret,nb,uram,u15⟩,mtz⟩
  have res : PathResult (view h).regs (view h).ram z :=
    ⟨ret.pc,ret.sp,ret.bx,(ret.keep 15 (by decide) (by decide)).trans (u15.trans r15),
      by rw [ret.keep 0 (by decide) (by decide)]; exact nb,
      by rw [ret.ram,uram]; exact PathEffect.scratch fr⟩
  have out := res.actual mtz
  exact ⟨.inl (out.endAt (seg.trans seg3)),out.value,out.effect.files⟩

private theorem childChdirSucceed (he : EnvValid c6iMetalLayout e) (seg : SegEnd w e sig b l h l2 c)
    {yP : View} (mtP : Matches yP (view c)) {R : Ram} (eff : ChdirEffect i (view h).ram R)
    (r15 : yP.regs[15] = (view h).regs[15])
    (cert : SysTransition.Driver.Framed.Safe.Proof n yP (fun z => ∃ u,
      ChdirReturned (view h).regs u z ∧ u.regs[0] = 0 ∧ u.ram = R ∧
      u.regs[15] = yP.regs[15])) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (ChildChdirStop w e sig b i l h) := by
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
  have files := eff.files.trans (mz.mono fun _ hp => FsRun.Records.input (FsRun.records_of_files hp))
  refine ⟨.inr ⟨s.body,s.ready,s.kernel,s.kept,s.data,s.backing,s.tables,s.memory,s.prior,s.mx,
    mtz.pc.trans ret.pc,(cr 4 (by decide)).trans ret.sp,(cr 3 (by decide)).trans ret.bx,
    (cr 15 (by decide)).trans ((ret.keep 15 (by decide) (by decide)).trans (u15.trans r15)),
    eff.keep.trans (mz.mono fun _ hq => hq.1),
    fun rt => (eff.tables rt).frame (mz.mono fun _ hp => FsRun.Records.input hp),
    FsRun.SameChannels.of_files files,
    by rw [cwdEq]; exact eff.cwd⟩,?_,files⟩
  rw [cr 0 (by decide),ret.keep 0 (by decide) (by decide),u0]
  decide

private theorem childChdirAfter (he : EnvValid c6iMetalLayout e) (rth : FsRun.RuntimeTables w h.cpu.external)
    (entry : FamilyFiles.AllowedEntry i (view h)) (seg : SegEnd w e sig b l h l2 c)
    {y1 x1 yP : View} (call1 : ChdirCall (view h).regs (view h).ram y1)
    (mt1 : Matches y1 x1) (post : Resolve.Post x1 0x123fe40 0x204d4a yP)
    (mtP : Matches yP (view c)) (pr : Kernel.Proofs.Direct.Present yP.ram) :
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l2 c (ChildChdirStop w e sig b i l h) := by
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
    exact childChdirFail he seg mtP fr r15 ((ChdirReplay.Framed.chdirErr back ok).weaken
      fun z ⟨u,hu,ur,um⟩ => ⟨u,hu,by rw [ur]; exact post.nonblocking,um,by rw [ur]⟩)
  have ino := (post.success ok).ino
  rw [r8] at ino
  rcases ino.symm with absent | small
  · exact childChdirFail he seg mtP fr r15 ((ChdirReplay.Framed.chdirNoEntS back ok absent).weaken
      fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  obtain ⟨nn,hino,hn⟩ : ∃ nn, memLoad yP.ram (0x123ff04#64) 32 = BitVec.ofNat 32 nn ∧
      nn < 256 :=
    ⟨_,ofNat_toNat32 _,small⟩
  by_cases dir : ((0xf000 : BitVec 32) &&& memLoad yP.ram (inodeAddr nn + 16#64) 32) = 0x4000
  case neg =>
    exact childChdirFail he seg mtP fr r15
      ((ChdirReplay.Framed.chdirNotDirS back ok hn hino dir).weaken
        fun z ⟨u,hu,u0,um,u15⟩ => ⟨u,hu,by rw [u0]; decide,um,u15⟩)
  have perm := ChdirReplay.Framed.chdirToPermS back bxr ok hn hino dir
  by_cases yes : FsRun.Resolve.curSearch yP.ram nn (memLoad yP.ram (entryAddr i + 0x2bc) 32)
  case neg =>
    exact childChdirFail he seg mtP fr r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.chdirNoSearchS back hz.1 yes).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,by rw [v0]; decide,vm,v15.trans hz.2⟩)
  obtain ⟨o,ho,hoo⟩ : ∃ o, memLoad yP.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o ∧ o < 256 :=
    ⟨_,ofNat_toNat32 _,oldY⟩
  have effS : ChdirEffect i (view h).ram (chdirStoreRam yP.ram i nn o) :=
    ChdirEffect.store fr pr hn hoo
  by_cases zero : o = 0
  · exact childChdirSucceed he seg mtP effS r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepZeroL back hz.1 yes hn ho hoo zero).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases used : inoId (chdirStoreRam yP.ram i nn o) o = 0
  · exact childChdirSucceed he seg mtP effS r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepUnusedL back hz.1 yes hn ho hoo zero used).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  by_cases held : inoRefs (chdirStoreRam yP.ram i nn o) o |||
      inoNlink (chdirStoreRam yP.ram i nn o) o = 0
  case neg =>
    exact childChdirSucceed he seg mtP effS r15 (perm.bind fun z hz =>
      (ChdirReplay.Framed.ChdirLow.keepHeldL back hz.1 yes hn ho hoo zero used held).weaken
        fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)
  have rtS : FsRun.RuntimeTables w (chdirStoreRam yP.ram i nn o) := chdirStoreTables rtY pr hn hoo
  have lo := chdirFreeIndex rtS zero held
  have ch := chdirFreeChange lo hoo rtS.boot.fs
  have eff := effS.release ch hoo
  exact childChdirSucceed he seg mtP eff r15 (perm.bind fun z hz =>
    (ChdirReplay.Framed.ChdirLow.freeOldL back hz.1 yes hn ho hoo zero used held rtS.boot.fs
      (by decide)).weaken
      fun t ⟨v,hv,v0,vm,v15⟩ => ⟨v,hv,v0,vm,v15.trans hz.2⟩)

private theorem childChdirFromCall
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
    ∃ m, Resume.PlanCost e sig (RowStep w e sig b) m l1 c1 (ChildChdirStop w e sig b i l h) := by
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
  refine (RunGuardCold.Cost.bindVariable (S := ChildChdirStop w e sig b i l h)
    ((pathTypedS b hw hm1 plan2).map (Q := RowStep w e sig b)
      fun _ _ _ _ _ hit => ⟨hw,.inr hit⟩) ?_).elim fun _ pl => ⟨_,pl⟩
  intro l2 c2 res
  have seg2 := FamilyFiles.resolveSegEnd b hw hm1 res
  obtain ⟨yP,post,mtP⟩ := res.result
  have pr : Kernel.Proofs.Direct.Present yP.ram := fun p hp => by
    rw [← mtP.mem p hp]
    exact res.ready.present p hp
  exact childChdirAfter he rth entry (seg1.trans seg2) call1 mt1 post mtP pr

theorem childChdirBody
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
        Frame Registry.fileBytes h.cpu.external c.cpu.external) := by
  have he := call.env
  have hw : valid w := rd.world
  have pc0 : (view h).pc = 0x204d20 := mt.pc.trans hd.pc
  have rth : FsRun.RuntimeTables w h.cpu.external := chdirEntryTables src ent fresh hd mt rd
  have first := followLeafV (sig := sig) (k := l) b (kernelHandler (sig := sig) he) rd kc
    (AvoidCert.atPc pc0 (ChdirReplay.Framed.chdirEnter (view h).regs (view h).flags
      (view h).ram entry.proc entry.sp entry.cap))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := ChildChdirStop w e sig b i l h)
    (first.map (Q := RowStep w e sig b) fun _ _ _ _ _ hit => ⟨hw,.inl hit⟩) (by
    rintro l1 c1 ⟨steps1,seg1,y1,call1,mt1⟩
    exact childChdirFromCall src call pre ent hist fresh hd mt entry rth hm steps1 seg1 call1 mt1)
  exact ⟨_,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir

namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open ProcessSwitch (Approach handlerEntry byUser approachAnswer)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (leafHistoryF)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.VisitMkdir.Framed (routedFile)
open RunGuardCold.Fresh (finishAt finishAtCwd)
open NetRun.DenialVisit (Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

open SlotModel.ChdirReplay in
private theorem chdirReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 16)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (chdirClosedF ent.origin nr cap)
    exact framedTables entry call (by omega) plan lt user
  have ev := handlerEntry entry
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (cost := 183)
    fun o => routedFile o nr (by decide) (by decide) Framed.Safe.routeChdir Framed.Safe.tail2084ec
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  rw [nr] at hd
  obtain ⟨_,_,plan⟩ := SlotModel.FsRun.Paths.VisitChdir.childChdirBody ev.src call pre ent hist fresh hd mt
    (allowedEntry ev.src ent fresh hd mt cap) rd kc hm
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,out,nb,bodyFrame⟩ :=
    byUser plan (fun s => (SlotModel.FsRun.VisitChmod.RowStep.check s).2.priv) atH cov ul user
  have covC := (path.traced atH cov).1
  have start : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => hp.records.input
  have frontFrame : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩
  have held : ∀ q, Exclusive (traceWith e sig b j) q → Exclusive c q :=
    fun q old => (PreservedTables.files (x := h) (y := c) bodyFrame).2 q
      (old.tables (start.trans frontFrame))
  rcases out with en | en
  · have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt en
    exact nonblockingExclusive entry call rp nb atC covC (by omega) tl user held
  have rp := finishAtCwd ev.src call pre ent hist rd kp dk fresh hd mt en
  have chk := (ev.log.user ev.src.user.cpu.ready.slot.user.cpl).1
  have ans := RunGuardCold.Fresh.VisitChdir.answerLeafFCwd call.env ev.here ev.src chk
    call rp (cost := 1) (by omega) nb
  obtain ⟨m,d,lo,upper,reply,_,pick,res,_,_⟩ := byUser ans
    (fun s => (Leaf.checked (b := b) ev.here.boot.1 s).2.priv) atC covC tl user
  have files := reply.fold (fun _ y => Frame Registry.fileBytes c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit =>
      prev.trans ((leafHistoryF hit).1.frame.mono RunGuardCold.Fresh.kept_files)
  exact ⟨m,d,by omega,upper,approachAnswer (pick.ready (by decide) res),pick.post.answer.roles,
    fun q old => (PreservedTables.files (x := c) (y := d) files).2 q (held q old)⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.chdirVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 16)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  rw [pre] at run old nr
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ := chdirReply ent issued (BitVec.eq_of_toNat_eq nr) lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (kept q old)

end Kernel.Proofs.Direct.ChildCreate
