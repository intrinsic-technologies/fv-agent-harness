import Kernel.Proofs.VisitStatPathLift
import Kernel.Proofs.VisitStatPathLocalReply
import Kernel.Proofs.AssemblyLocalRow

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
theorem filterKeep {p : Addr} (hp : FilterBytes p) : Inputs p ∧ ¬ Scratch p := by
  have rr : 0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9c0 + 22 := hp
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold Scratch Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem filterOutside (i : Fin 16) {p : Addr} (hp : FilterBytes p) : Inputs p ∧ OutsideCall i p := by
  have rr : 0x62a9c0 ≤ p.toNat ∧ p.toNat < 0x62a9c0 + 22 := hp
  refine ⟨(filterKeep hp).1,?_⟩
  have := i.isLt
  unfold OutsideCall Schedule.OutsideTF Window
  rw [Schedule.procTF_nat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StatReturn.filter {rs : Direct.ProcessRun.Regs} {z : View}
    (out : StatReturn rs m r z) (mt : Matches z (view c))
    (fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view h).ram m) :
    Frame FilterBytes (view h).ram (view c).ram := by
  have last : Frame Inputs m (view c).ram := out.ram ▸ mt.mem
  exact (fr.trans (last.mono fun _ hp => hp.1)).mono fun _ hp => filterKeep hp

theorem vLookupL (start : StatAt w e sig b i l h k a) (handler : KernelHandler w e sig) :
    ∃ n, Resume.PlanCost e sig (VStatTick w e sig i b) n k a
      (fun t c => (StatEnd w e sig b l h t c ∧ Frame FilterBytes (view h).ram (view c).ram) ∨
        StatBuffer w e sig b i k a h t c) := by
  rcases start.inv.lookup with ⟨n,r,nb,done⟩ | ⟨idx,small,fill⟩
  · refine ⟨n,(vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
      start.run.ready start.run.kernel (fun hit => .inl hit) done).weaken ?_⟩
    rintro t c ⟨_,last,y,out,mt⟩
    exact .inl ⟨out.endAt mt (start.run.trans last) start.inv.frame nb,
      StatReturn.filter out mt start.inv.frame⟩
  have first := vFollowLeaf (B := VStep w e sig i) (base := b) (k := k) handler
    start.run.ready start.run.kernel (fun hit => .inl hit) fill
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (17+m) k a
      (fun t c => (StatEnd w e sig b l h t c ∧ Frame FilterBytes (view h).ram (view c).ram) ∨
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

theorem vBufferFinishL {u : Nat} {d : PlatformState} {z : View}
    (buf : StatBuffer w e sig b i k a h t c)
    (start : StatAt w e sig b i l h k a) (handler : KernelHandler w e sig)
    (copy : SegEnd w e sig b t c u d)
    (result : Copy32Result i (view h).regs[2] 0x204302 (view c) z) (mt : Matches z (view d)) :
    Resume.PlanCost e sig (VStatTick w e sig i b) 5 u d (fun t f =>
      StatEnd w e sig b l h t f ∧ Frame FilterBytes (view h).ram (view f).ram) := by
  have back := buf.buffer.1.copied buf.buffer.2 result mt.mem mt.pc mt.regs
  have ep := back.finishStat start.inv
  refine (vFollowLeaf (B := VStep w e sig i) (base := b) (k := u) handler
    copy.ready copy.kernel (fun hit => .inl hit) ep).weaken ?_
  rintro v f ⟨_,last,y,out,rel⟩
  have run := ((start.run.trans buf.run).trans copy).trans last
  exact ⟨out.endAt rel run (start.inv.frame.trans (copiedFrame back.frame)) back.nonblocking,
    StatReturn.filter out rel (start.inv.frame.trans (copiedFrame back.frame))⟩

theorem vStatFinishL (start : StatAt w e sig b i l h k a)
    (entry : AllowedEntry i (view h)) (handler : KernelHandler w e sig) :
    ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) m k a (fun t c => StatEnd w e sig b l h t c ∧ Frame FilterBytes (view h).ram (view c).ram) := by
  obtain ⟨n,path⟩ := vLookupL start handler
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (n+m) k a
      (fun t c => StatEnd w e sig b l h t c ∧ Frame FilterBytes (view h).ram (view c).ram) by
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
  exact vBufferFinishL buf start handler seg res mt

theorem vStatBodyL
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
      (fun t c => StatEnd w e sig b l h t c ∧ Frame FilterBytes (view h).ram (view c).ram) := by
  obtain ⟨n,pos,path⟩ := vStatFront src call pre ent hist fresh hd mt entry pc rd kc hm
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable path
    (S := fun t c => StatEnd w e sig b l h t c ∧ Frame FilterBytes (view h).ram (view c).ram)
    fun start => vStatFinishL start entry (kernelHandler call.env)
  exact ⟨n+m,by omega,full⟩

theorem vStatRepliedL {cost : Nat}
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
        Frame FilterBytes (traceWith e sig b j).cpu.external c.cpu.external) := by
  have hw : valid w := p.boot.1
  obtain ⟨c0,first⟩ := frontPlan call nr low ordinary route land
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable
    (first.map (Q := StatVisit w e sig i b) fun _ _ _ _ _ hit => .inl hit).history
    (S := fun l c => (Replied w e sig b j i ip l c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) ∧
        Frame FilterBytes (traceWith e sig b j).cpu.external c.cpu.external) (by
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
    obtain ⟨count,_,body⟩ := vStatBodyL src call pre ent hist fresh hd mt entry pc rd kc hm
    have toH : Frame FilterBytes (traceWith e sig b j).cpu.external h.cpu.external :=
      (ent.frame.mono fun _ hp => (filterKeep hp).1).trans
        ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => filterOutside i hp)
    exact ⟨count,(body.map (Q := StatVisit w e sig i b) fun _ _ _ _ _ hit => .inr hit).weaken
      fun out => ⟨⟨finishAt src call pre ent hist rd kp dk fresh hd mt out.1.1,out.1.2⟩,
        toH.trans out.2⟩⟩)
  exact ⟨c0+(162 + ((9 + cost) + 2))+m,by omega,path⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes filterKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

theorem answerLeafL (he : EnvValid c6iMetalLayout e)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip l c) (long : j+1+cost ≤ l)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) :
    Resume.PlanCost e sig (NetRun.DenialVisit.Leaf HistKept w e sig) 14 l c (fun l' d =>
      (Pick w e sig b j n i ip (view c).regs[0] cost l' d ∧ Assembly.Slice.UserResources w d ∧
        Frame (FreshKeep i) (traceWith e sig b j).cpu.external d.cpu.external) ∧
      Frame FilterBytes c.cpu.external d.cpu.external) := by
  apply (replyLeafPlan (l := l) he rp.reply rp.top rp.state value rp.ready rp.kernel).weaken
  rintro l' d ⟨reply,lo,rd,kc,kp',dk',t,atS,tram,mt⟩
  have frT : Frame FilterBytes (view c).ram t.ram := by
    rw [tram]
    have ra := SlotModel.SysTransition.rax_nat i
    have hi := i.isLt
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q hq lo hi'
    have rr : 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9c0 + 22 := hq
    omega
  exact ⟨answerPost p src chk call rp long reply lo rd kc kp' dk' atS tram mt,
    frT.trans (mt.mem.mono fun _ hp => (filterKeep hp).1)⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitStatPath
