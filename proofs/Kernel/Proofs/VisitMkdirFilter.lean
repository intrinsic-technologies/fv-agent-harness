import Kernel.Proofs.VisitMkdirLocal
import Kernel.Proofs.VisitMkdirBody
import Kernel.Proofs.FamilyPathsReturnFilter

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inodeAddr_bounds)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b h : PlatformState} {j k l n : Nat} {ip : Addr} {x y : View}
  {m r t : Ram} {rs : Regs}

theorem filterInputs (p : Addr) (hp : FilterBytes p) : Inputs p :=
  Assembly.Slice.FamilyPaths.VisitMkdir.filterInput p hp

theorem filterScratch (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m r) :
    Frame FilterBytes m r :=
  fr.mono fun p hp => ⟨filterInputs p hp,by
    change Window 0x62a9c0 22 p at hp
    unfold pathScratch Window at *
    omega⟩

theorem effectScratch (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m r) :
    PathEffectF m r :=
  ⟨.scratch fr,filterScratch fr⟩

theorem effectTrans (f : PathEffectF m r) (g : PathEffectF r t) : PathEffectF m t :=
  ⟨f.effect.trans g.effect,f.filter.trans g.filter⟩

theorem resultF {r0 : Addr} (ret : PathReturn rs r0 r x) (nb : r0 ≠ 0x4000000000000000)
    (ef : PathEffectF m r) : PathResultF rs m x :=
  ⟨ret.result nb ef.effect,by rw [ret.ram]; exact ef.filter⟩

theorem resultBefore (h : PathResultF rs r x) (ef : PathEffectF m r) : PathResultF rs m x :=
  ⟨h.result.before ef.effect,ef.filter.trans h.filter⟩

theorem resultActual (h : PathResultF rs m x) (mt : Matches x y) : PathResultF rs m y :=
  ⟨h.result.actual mt,h.filter.trans (mt.mem.mono filterInputs)⟩

structure PreparedF (rs : Regs) (m n : Ram) : Prop where
  exit : MkdirExit rs n
  effect : PathEffectF m n

theorem PreparedF.spill (h : PreparedF rs m r) {q : Nat}
    {a : Addr} {v : BitVec q} (lo : 0x123fec0 ≤ a.toNat) (hi : a.toNat+q/8 ≤ 0x123fee8) :
    PreparedF rs m (memStore r a v) := by
  have frame : Frame (fun p => ¬ Window 0x123fec0 40 p) r (memStore r a v) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l u
    exact hp ⟨by omega,by omega⟩
  refine ⟨h.exit.frame (frame.mono ?_),effectTrans h.effect (effectScratch (frame.mono ?_))⟩
  · intro p hp
    unfold Window at hp ⊢
    omega
  · intro p hp hit
    apply hp.2
    left
    unfold Window at hit ⊢
    omega

def StopF (rs : Regs) (m : Ram) (y : View) : Prop :=
  PathResultF rs m y ∨
    ∃ n i, PreparedF rs m n ∧ mkdirParentOk n ∧ 0 < i ∧ i < 256 ∧ inoId n i = 0 ∧
      MkdirFill n i y

theorem PreparedF.enospc (h : PreparedF rs m r) (pc : x.pc = 0x2047ae)
    (sp : x.regs[4] = 0x123fec0) (cx : x.regs[1] = 0xffffffffffffffe4) (ram : x.ram = r) :
    PhysicalJournal.Cert 12 x (StopF rs m) :=
  (h.exit.finish pc sp cx ram).weaken fun _ ret =>
    .inl (resultF ret (mkdirCode_nonblocking _) h.effect)

theorem PreparedF.scan (h : PreparedF rs m r) (par : mkdirParentOk r) :
    ∃ cost, ∀ y, MkdirScan r 1 y → y.pc = 0x2046e0 → PhysicalJournal.Cert cost y (StopF rs m) := by
  rcases PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirSlots r 255 (i := 1) rfl (by decide) with
    ⟨cost,i,pos,hi,free,run⟩ | ⟨cost,run⟩
  · refine ⟨cost+5,fun y start pc => (run y start pc).bind ?_⟩
    rintro z ⟨ip,test⟩
    exact (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirTested.clearCall test ip hi free).weaken
      fun _ fill => .inr ⟨r,i,h,par,pos,hi,free,fill⟩
  · refine ⟨cost+(2+12),fun y start pc => (run y start pc).bind ?_⟩
    rintro z ⟨ip,sp,ram⟩
    refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirFull ip).bind ?_
    rintro t ⟨next,stack,cx,mem⟩
    exact h.enospc next (stack.trans sp) cx (mem.trans ram)

theorem PreparedF.limit (h : PreparedF rs m r) (par : mkdirParentOk r) :
    ∃ cost, ∀ y : View, y.pc = 0x2046a0 → y.regs[4] = 0x123fec0 → y.regs[5] = 0x123ff10 →
      y.regs[14] = rs[2] → y.ram = r → PhysicalJournal.Cert cost y (StopF rs m) := by
  by_cases limit : nextInode r = 0xffffffffffffffff
  · refine ⟨3+12,fun y pc sp _ _ ram =>
      (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirLimit pc).bind ?_⟩
    rintro z ⟨ip,cx,keep,mem⟩
    rw [ram,ite_eq_left limit] at ip
    exact h.enospc ip ((keep 4 (by decide) (by decide)).trans sp) cx (mem.trans ram)
  have updated : PreparedF rs m (modeRam r rs[2]) := h.spill (by decide) (by decide)
  obtain ⟨cost,run⟩ := updated.scan (par.mode _)
  refine ⟨3+(6+cost),fun y pc sp bp mode ram =>
    (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirLimit pc).bind ?_⟩
  rintro z ⟨ip,_,keep,mem⟩
  rw [ram,ite_eq_right limit] at ip
  refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirStart ip
    ((keep 4 (by decide) (by decide)).trans sp) ((keep 5 (by decide) (by decide)).trans bp)).bind ?_
  rintro t ⟨next,scan⟩
  rw [mem,ram,keep 14 (by decide) (by decide),mode] at scan
  exact run t scan next

theorem fromAccessF (i : Fin 16) {d : Nat} (h : PreparedF rs m (parentRam r d)) (hd : d < 256) :
    ∃ cost, ∀ y, MkdirAccess i rs (parentRam r d) d y →
      PhysicalJournal.Cert cost y (StopF rs m) := by
  have saved : PreparedF rs m (uidRam i (parentRam r d)) := h.spill (by decide) (by decide)
  by_cases perm : deniedBits i (parentRam r d) d &&& 3 = 0
  · obtain ⟨cost,run⟩ := saved.limit (mkdirParentOk.uid i r hd)
    refine ⟨2+cost,fun y a => (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirAccess.check a).bind ?_⟩
    rintro z ⟨pc,regs,ram⟩
    exact run z (pc.trans (ite_eq_left perm)) (by rw [regs,a.sp]) (by rw [regs,a.bp])
      (by rw [regs,a.mode]) (ram.trans a.ram)
  · refine ⟨2+8,fun y a => (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirAccess.check a).bind ?_⟩
    rintro z ⟨pc,regs,ram⟩
    refine (saved.exit.restore (pc.trans (ite_eq_right perm)) (by rw [regs,a.sp])
      (v := 0xfffffffffffffff3) (by rw [regs,a.error]) (ram.trans a.ram)).weaken ?_
    exact fun _ ret => .inl (resultF ret (by decide) saved.effect)

theorem fromParentF (i : Fin 16) {d : Nat} (h : PreparedF rs m r)
    (hd : d < 256) (word : memLoad r 0x123fedc#64 32 = BitVec.ofNat 32 d) :
    ∃ cost, ∀ y, MkdirParent i rs r y → PhysicalJournal.Cert cost y (StopF rs m) := by
  have spill : PreparedF rs m (parentRam r d) := h.spill (by decide) (by decide)
  by_cases gone : inoNlink (parentRam r d) d = 0
  · refine ⟨5+(2+8),fun y parent =>
      (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirParent.link parent hd word).bind ?_⟩
    intro z link
    refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirNoParent
      (link.pc.trans (ite_eq_left gone))).bind ?_
    rintro t ⟨pc,sp,ax,ram⟩
    refine (spill.exit.restore pc (sp.trans link.sp) ax (ram.trans link.ram)).weaken ?_
    exact fun _ ret => .inl (resultF ret (by decide) spill.effect)
  · obtain ⟨cost,run⟩ := fromAccessF i spill hd
    refine ⟨5+(9+cost),fun y parent =>
      (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirParent.link parent hd word).bind ?_⟩
    intro z link
    exact (PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirLink.access link hd gone).bind run

theorem routeF {i : Fin 16} (h : MkdirResolved i rs m x) :
    ∃ cost, PhysicalJournal.Cert cost x (StopF rs m) := by
  have pre : PreparedF rs m x.ram := ⟨⟨h.saved,h.ret⟩,effectScratch h.frame⟩
  rcases PathsReplay.Direct.SlotModel.FsRun.Paths.MkdirResolved.tests h with
    ⟨cost,r0,nb,done⟩ | ⟨hd,ready⟩
  · exact ⟨cost,done.weaken fun _ ret => .inl (resultF ret nb pre.effect)⟩
  · obtain ⟨cost,run⟩ := fromParentF i pre hd (by simp)
    exact ⟨7+cost,ready.bind run⟩

theorem clearedEffectF {i : Nat} (h : MkdirCleared m i x)
    (pos : 0 < i) (hi : i < 256) (free : inoId m i = 0)
    (par : ((memLoad m 0x123fec8 64).setWidth 32).toNat < 256)
    (names : Frame (nameOutside i) (mkdirHeader x.ram i) r) :
    PathEffectF m r := by
  have bounds := inodeAddr_bounds hi
  have writes := mkdirWrites hi names
  have off : Frame (fun p => clearOutside i p ∧ mkdirUntouched i p) m r :=
    (h.frame.mono fun _ hp => hp.1).trans (writes.mono fun _ hp => hp.2)
  refine ⟨h.effect pos hi free par names,off.mono ?_⟩
  intro p hp
  have inp := filterInputs p hp
  change Window 0x62a9c0 22 p at hp
  unfold clearOutside mkdirUntouched Window at *
  exact ⟨⟨inp,by omega,by omega⟩,by omega,by omega,by omega⟩

theorem clearedSuccessF {i : Nat} (h : MkdirCleared m i x) (ex : MkdirExit rs m)
    (pos : 0 < i) (hi : i < 256) (free : inoId m i = 0)
    (par : ((memLoad m 0x123fec8 64).setWidth 32).toNat < 256) :
    ∃ cost, PhysicalJournal.Cert (6+(7+cost)+15) x (PathResultF rs m) := by
  obtain ⟨cost,n,names,code⟩ := h.named hi
  have exit := h.exit hi (mkdirWrites hi names) ex
  have effect := clearedEffectF h pos hi free par names
  refine ⟨cost,code.bind ?_⟩
  intro y named
  exact (named.returned exit).weaken fun _ ret => resultF ret (mkdirCode_nonblocking _) effect

variable [Kernel.Proofs.NetworkConfig]

theorem resolvedFollowF {i : Fin 16} (hr : MkdirResolved i rs m x) (base : PlatformState)
    (handler : KernelHandler w e sig) (rd : HighCert.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) := by
  obtain ⟨n,route⟩ := routeF hr
  have path := pathWalkS (k := k) base handler rd.toReady ks hm mt route
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro j b ⟨_,first,mem,y,stop,rel⟩
  rcases stop with ret | ⟨s,p,prep,par,pos,hi,free,fill⟩
  · exact ⟨0,.here ⟨first,resultActual ret rel⟩⟩
  have clear := clearPlanS (k := j) fill rel hi handler (pathHighReady rd first) first.kernel
  have copy := pathCopyS base rd.world mem clear
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (Direct.Fill.cost 8296+r)
      j b (fun l c => SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨Direct.Fill.cost 8296+r,plan⟩
  apply RunGuardCold.Cost.bindVariable copy
  rintro t d ⟨second,mem',z,cleared,same⟩
  obtain ⟨cost,cert⟩ := clearedSuccessF cleared prep.exit pos hi free par
  refine ⟨6+(7+cost)+15,(pathWalkS (k := t) base handler second.ready second.kernel
    mem' same cert).weaken ?_⟩
  rintro l c ⟨_,last,_,u,out,matchC⟩
  exact ⟨(first.trans second).trans last,resultBefore (resultActual out matchC) prep.effect⟩

theorem callPlanF {i : Fin 16} (hc : MkdirCall i rs m x) (mt : Matches x (view a))
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) := by
  obtain ⟨n,_,pre⟩ : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a
      (Resolve.CallResult w e sig k a 0x123fe00 0x204628) := by
    refine Resolve.resolvePlanS handler inputs.ready ks hm (mt.pc.trans hc.pc)
      (by rw [mt.regs]; exact hc.sp) ⟨by decide,by decide⟩ (hc.fetch mt)
      (by rw [mt.regs]; exact hc.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
      ?_ (hc.outputs mt) (by decide) inputs.cwd inputs.parents
    · rw [mt.regs,hc.path]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name,hc.path]
      decide
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c)) by
    obtain ⟨r,plan⟩ := this
    exact ⟨n+r,plan⟩
  apply RunGuardCold.Cost.bindVariable pre
  intro j b res
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  obtain ⟨y,post,same⟩ := res.result
  have resolved := hc.resolved mt word post
  obtain ⟨r,tail⟩ := resolvedFollowF (k := j) resolved base handler (pathHighReady inputs.ready seg)
    res.kernel res.memory same
  exact ⟨r,tail.weaken fun out => ⟨seg.trans out.1,out.2⟩⟩

theorem mkdirBodyF {i : Fin 16} {n : Nat}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 12 0x200cae x)
    (mt : Matches x (view h)) (entry : FamilyFiles.AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (BodyTick w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame FilterBytes h.cpu.external c.cpu.external) := by
  have pc : (view h).pc = 0x2045f0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have first := pathWalkS (k := l) b handler rd kc hm (.refl _) (AvoidCert.atPc pc
    (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter (view h).regs (view h).flags
      (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ r, Resume.PlanCost e sig (Resolve.CallTickS w e sig) (17+r) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
        Frame FilterBytes h.cpu.external c.cpu.external) by
    obtain ⟨r,plan⟩ := this
    exact ⟨17+r,by omega,pathTypedS b rd.world hm plan⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,z,out,rel⟩
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := callPlanF (k := t) out rel entry.ret b handler inputs front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,result.filter⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir
