import Kernel.Proofs.ChildCreatePeerFstat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (OrdinaryCall PhysicalRow VisitInvariant GuardedUpdate
  DebugProtection guardedUpdatePlan prefixVisitEffects transferHeld LocalRow)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept FreshKeep Replied finishAt SegEnd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep OutsideCall)
open Kernel.Proofs.Direct.ProcessRun (field lm)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {j k l t n nr : Nat} {i : Fin 16} {ip r : Addr}
    {x y : View} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
private theorem StatReturn.childTables {rs : Direct.ProcessRun.Regs} {z : View}
    (out : StatReturn rs m r z) (mt : Matches z (view c))
    (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view h).ram m) :
    Frame Direct.FsRun.TableBytes (view h).ram (view c).ram := by
  have last : Frame Inputs m (view c).ram := out.ram ▸ mt.mem
  exact (fr.trans (last.mono fun _ hp => hp.1)).mono fun _ hp => ⟨hp.records.input,FstatVisit.childTableOutside hp⟩

private theorem childLookup (start : StatAt w e sig b i l h k a) (handler : KernelHandler w e sig) :
    ∃ n, Resume.PlanCost e sig (VStatTick w e sig i b) n k a
      (fun t c => (StatEnd w e sig b l h t c ∧ Frame Direct.FsRun.TableBytes (view h).ram (view c).ram) ∨
        StatBuffer w e sig b i k a h t c) := by
  rcases start.inv.lookup with ⟨n,r,nb,done⟩ | ⟨idx,small,fill⟩
  · refine ⟨n,(vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
      start.run.ready start.run.kernel (fun hit => .inl hit) done).weaken ?_⟩
    rintro t c ⟨_,last,y,out,mt⟩
    exact .inl ⟨out.endAt mt (start.run.trans last) start.inv.frame nb,
      StatReturn.childTables out mt start.inv.frame⟩
  have first := vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
    start.run.ready start.run.kernel (fun hit => .inl hit) fill
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (17+m) k a
      (fun t c => (StatEnd w e sig b l h t c ∧ Frame Direct.FsRun.TableBytes (view h).ram (view c).ram) ∨
        StatBuffer w e sig b i k a h t c) by
    obtain ⟨m,path⟩ := this
    exact ⟨17+m,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨before,seg1,y,kind,matchY⟩
  obtain ⟨m,call⟩ := (kind.transfer matchY).copy small
  refine ⟨m,(vFollowLeaf (B := VStep w e sig i) (base := b) (k := t) handler
    seg1.ready seg1.kernel (fun hit => .inl hit) call).weaken ?_⟩
  rintro u d ⟨after,seg2,z,inv,matchZ⟩
  have buf := inv.transfer matchZ
  have run := seg1.trans seg2
  have ctx := start.ctx.after run (statFrame buf.2)
  have mem := (before.trans after).fold (fun _ v => restricted w v.cpu.external) start.mem
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  exact .inr ⟨run,ctx,mem,buf⟩

private theorem childBufferFinish {u : Nat} {d : PlatformState} {z : View}
    (buf : StatBuffer w e sig b i k a h t c)
    (start : StatAt w e sig b i l h k a) (handler : KernelHandler w e sig)
    (copy : SegEnd w e sig b t c u d)
    (result : Copy32Result i (view h).regs[2] 0x204302 (view c) z) (mt : Matches z (view d)) :
    Resume.PlanCost e sig (VStatTick w e sig i b) 5 u d (fun t f =>
      StatEnd w e sig b l h t f ∧ Frame Direct.FsRun.TableBytes (view h).ram (view f).ram) := by
  have back := buf.buffer.1.copied buf.buffer.2 result mt.mem mt.pc mt.regs
  have ep := back.finishStat start.inv
  refine (vFollowLeaf (B := VStep w e sig i) (base := b) (k := u) handler
    copy.ready copy.kernel (fun hit => .inl hit) ep).weaken ?_
  rintro v f ⟨_,last,y,out,rel⟩
  have run := ((start.run.trans buf.run).trans copy).trans last
  exact ⟨out.endAt rel run (start.inv.frame.trans (copiedFrame back.frame)) back.nonblocking,
    StatReturn.childTables out rel (start.inv.frame.trans (copiedFrame back.frame))⟩

private theorem childStatFinish (start : StatAt w e sig b i l h k a)
    (entry : AllowedEntry i (view h)) (handler : KernelHandler w e sig) :
    ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) m k a (fun t c =>
      StatEnd w e sig b l h t c ∧ Frame Direct.FsRun.TableBytes (view h).ram (view c).ram) := by
  obtain ⟨n,path⟩ := childLookup start handler
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (n+m) k a
      (fun t c => StatEnd w e sig b l h t c ∧ Frame Direct.FsRun.TableBytes (view h).ram (view c).ram) by
    obtain ⟨m,plan⟩ := this
    exact ⟨n+m,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  intro t c stage
  rcases stage with done | buf
  · exact ⟨0,.here done⟩
  obtain ⟨len,cert⟩ := copy32TrackS buf.buffer.1 entry.proc buf.ctx (by decide)
  have copy := vOutPlanS (B := VStep w e sig i) (base := b) (k := t) handler buf.ctx.ready
    buf.run.kernel buf.mem entry.slot (fun hit => .inr (.inr hit)) cert
  refine ⟨len+1+5,copy.bind ?_⟩
  rintro u d ⟨seg,z,res,mt⟩
  exact childBufferFinish buf start handler seg res mt

private theorem childStatBody
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (pc : (view h).pc = 0x204250) (rd : SlotModel.Ready w e h)
    (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (VStatTick w e sig i b) cost l h
      (fun t c => StatEnd w e sig b l h t c ∧ Frame Direct.FsRun.TableBytes (view h).ram (view c).ram) := by
  obtain ⟨n,pos,path⟩ := vStatFront src call pre ent hist fresh hd mt entry pc rd kc hm
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable path
    (S := fun t c => StatEnd w e sig b l h t c ∧ Frame Direct.FsRun.TableBytes (view h).ram (view c).ram)
    fun start => childStatFinish start entry (kernelHandler call.env)
  exact ⟨n+m,by omega,full⟩

theorem childStatReplied {cost : Nat}
    (p : Assembly.Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = r)
    (low : r.toNat < 36) (ordinary : r ≠ 19)
    (route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r cost)
    (land : SysTransition.handler r.toNat = 0x204250)
    (cap : field (traceWith e sig b j) i lm.procFsCapOff ≠ 0) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (StatVisit w e sig i b) m (j+1)
      (traceWith e sig b (j+1)) (fun l c =>
        (Replied w e sig b j i ip l c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) ∧
        Frame Direct.FsRun.TableBytes (traceWith e sig b j).cpu.external c.cpu.external) := by
  have hw : valid w := p.boot.1
  obtain ⟨c0,first⟩ := frontPlan call nr low ordinary route land
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable
    (first.map (Q := StatVisit w e sig i b) fun _ _ _ _ _ hit => .inl hit).history
    (S := fun l c => (Replied w e sig b j i ip l c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) ∧
        Frame Direct.FsRun.TableBytes (traceWith e sig b j).cpu.external c.cpu.external) (by
    rintro l h ⟨_,_,k,a,pre,ent,leaves,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have hist := leaves.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
      fun _ _ _ _ _ hit => leafHistory hit
    have pc : (view h).pc = 0x204250 := by rw [mt.pc,hd.pc,nr,land]
    have ticks : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1)
        (traceWith e sig b (j+1)) l h :=
      (pre.map fun _ _ _ _ _ s => .inl s).trans (hist.map fun _ _ _ _ _ s => .inr (.inl s))
    have hm : restricted w h.cpu.external :=
      ticks.fold (fun _ z => restricted w z.cpu.external) p.restricted
        fun _ _ _ _ prev _ hit =>
          prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
    have entry := allowedEntry src ent fresh hd mt cap
    obtain ⟨count,_,body⟩ := childStatBody src call pre ent hist fresh hd mt entry pc rd kc hm
    have toH : Frame Direct.FsRun.TableBytes (traceWith e sig b j).cpu.external h.cpu.external :=
      (ent.frame.mono fun _ (hp : Direct.FsRun.TableBytes _) => hp.records.input).trans
        ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩)
    exact ⟨count,(body.map (Q := StatVisit w e sig i b) fun _ _ _ _ _ hit => .inr hit).weaken
      fun out => ⟨⟨finishAt src call pre ent hist rd kp dk fresh hd mt out.1.1,out.1.2⟩,
        toH.trans out.2⟩⟩)
  exact ⟨c0+(162 + ((9 + cost) + 2))+m,by omega,path⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath

namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits ordinaryCallPlan debugProtection)
open SlotModel.SysTransition (IssuedCall PidStep AnswerWords OutsideCall)
open RunGuardCold (AnswerReady)
open SlotModel.FsRun.FamilyFiles.FstatVisit (ordinaryCpu)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (childStatReplied StatVisit deniedAnswerF)
open ProcessSwitch (handlerEntry byUser approachAnswer Approach)
open Assembly.Slice (UserResources Refused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j k l m n cost : Nat} {i : Fin 16} {ip r : Addr}

theorem framedTables (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig) cost
      (j+1) (traceWith e sig b (j+1)) (fun t d =>
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t d ∧
        j+1+cost ≤ t ∧ ∃ k a,
          SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a m r t d))
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot)
    plan fun s => .inl s
  obtain ⟨t,d,jt,tl,_,_,path,lo,k,a,out⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have p := entry.here
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
  have ready : AnswerReady w e sig b (UserResources w) i r t d :=
    RunGuardCold.refusedReady p src call pos
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers out.queued⟩
  have outer : Frame (fun q => OutsideCall i q ∧ Inputs q) (traceWith e sig b j).cpu.external
      d.cpu.external := fun q hq => (out.frame q hq).trans (out.entry.frame q hq.2)
  exact ⟨t,d,by omega,tl,approachAnswer ready,out.queued.toScheduledAnswer.roles,
    fun _ old => old.tables (outer.mono fun _ hp => ⟨hp.call i,hp.records.input⟩)⟩

private theorem statReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rax : regRax (traceWith e sig b j).cpu = 8 ∨ regRax (traceWith e sig b j).cpu = 9)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  let r := regRax (traceWith e sig b j).cpu
  have routeInfo : ∃ len, r.toNat < 36 ∧ r ≠ 19 ∧
      SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e r len ∧
      SlotModel.SysTransition.handler r.toNat = 0x204250 := by
    unfold r
    rcases rax with small | big
    · rw [small]
      exact ⟨12,by decide,by decide,SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeStat,rfl⟩
    · rw [big]
      exact ⟨10,by decide,by decide,SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeLstat,rfl⟩
  obtain ⟨len,low,ordinary,route,land⟩ := routeInfo
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (deniedAnswerF ent.origin rfl low route cap)
    exact framedTables entry call (by omega) plan lt user
  obtain ⟨_,pos,plan⟩ := childStatReplied entry.here entry.src call rfl low ordinary route land cap
  have kernel : ∀ {t a d o}, StatVisit w e sig i b t a d o → a.cpu.CPL = 0 := by
    rintro t a d o (ord | vt)
    · exact (ordinaryCpu entry.here.boot.1 ord).priv
    exact vt.2.1.2.2.2.2.1.priv
  obtain ⟨t,c,jt,tl,path,atC,⟨rp,nb⟩,tables⟩ :=
    byUser plan kernel rfl entry.here.covered lt user
  exact nonblockingTables entry call rp nb atC (path.traced (b₀ := b) rfl entry.here.covered).1
    (by omega) tl user tables

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.statVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 8 ∨
        (traceWith e sig b d).cpu.GPR[0].toNat = 9)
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
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ := statReply ent issued
    (nr.imp (fun h => BitVec.eq_of_toNat_eq h) (fun h => BitVec.eq_of_toNat_eq h)) lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (kept q old)

end Kernel.Proofs.Direct.ChildCreate
