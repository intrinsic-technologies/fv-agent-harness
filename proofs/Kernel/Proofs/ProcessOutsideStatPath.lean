import Kernel.Proofs.ProcessOutsideStatCert
import Kernel.Proofs.ProcessOutsideStatFollow
import Kernel.Proofs.ProcessOutRenameResolve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (HistKept SegEnd)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
set_option pp.structureInstances false

open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.ProcessRun (field fieldAddr field_load lm)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h c : PlatformState} {i : Fin 16} {l k j t n nr : Nat} {ip : Addr} {x y : View}

theorem refused
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (pc : (view h).pc = 0x204250)
    (cap : field (traceWith e sig b j) i lm.procFsCapOff = 0)
    (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e h) (kc : KernelState h) :
    Resume.PlanCost e sig Step 4 l h (StatEnd w e sig b l h) := by
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have word := hd.word
  rw [sp] at word
  have proc : (view h).regs[7] = Direct.ProcessRun.entryAddr i := by
    rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
  have capWord : memLoad (view h).ram (fieldAddr i 708) 32 = 0 := by
    have inp := SlotModel.ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
    rw [mt.mem.load (n := 32) inp,hd.mem,
      fresh.afterPush.frame.load (n := 32) (SlotModel.ProcessRun.call_outside_field i
        (off := 708) (by decide) (by decide))]
    exact (ent.frame.load inp).trans ((field_load _ i (off := 708) (by decide)).trans
      (congrArg UInt32.toBitVec cap))
  have cert := AvoidCert.atPc pc (Cert.VisitStatPath.statRefusesF i
    (view h).regs (view h).flags (view h).ram proc (by rw [mt.regs,sp])
    ((mt.mem.load (by direct_bounds)).trans word) capWord)
  apply (follow (k := l) (b := b) handler rd kc cert).weaken
  rintro t d ⟨_,seg,z,out,rel⟩
  have ret : StatReturn (view h).regs (view h).ram 0xfffffffffffffff3 z :=
    ⟨out.pc,out.sp,out.keep 3 (by decide) (by decide),out.keep 15 (by decide) (by decide),
      out.value,out.memory⟩
  exact ret.endAt rel seg (.refl _) (by decide)

theorem resolveAt (resolve : ResolvePrefix) (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : StatCall (view h).regs (view h).ram (view c))
    (ctx : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ResolveTick w e sig) cost t c
      (SlotModel.FsRun.Resolve.Linked.CallResult w e sig t c 0x123fe10 0x204282) := by
  refine resolve handler ctx.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ ctx.layout ctx.tree ctx.back ctx.slot ?_
    ?_ out.outputs (by decide) ctx.cwd ctx.parents
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

theorem front (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (pc : (view h).pc = 0x204250) (rd : SlotModel.Ready w e h)
    (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost l h (StatAt w e sig b i l h) := by
  have handler : KernelHandler w e sig := kernelHandler call.env
  have start := follow (b := b) (k := l) handler rd kc (AvoidCert.atPc pc
    (Cert.statCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig Step (14+m) l h (StatAt w e sig b i l h) by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have ctx := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
  have hc := filesRestricted first rd.world hm
  obtain ⟨p,_,middle⟩ := resolveAt (t := t) resolve handler entry out ctx first.kernel hc
  refine ⟨p,(middle.map (Q := Step) fun _ _ _ _ _ hit => hit.2).weaken ?_⟩
  intro u d linked
  have result := linked.original
  have second := resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  have fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view c).ram (view d).ram :=
    fun p hp => (ready.frame p hp).trans (out.frame p hp).symm
  exact ⟨first.trans second,ctx.context.after second fr,result.memory,ready⟩

theorem lookup (start : StatAt w e sig b i l h k a) (handler : KernelHandler w e sig) :
    ∃ n, Resume.PlanCost e sig Step n k a
      (fun t c => StatEnd w e sig b l h t c ∨ StatBuffer w e sig b i k a h t c) := by
  rcases Cert.StatResolved.lookup start.inv with ⟨n,r,nb,done⟩ | ⟨idx,small,fill⟩
  · refine ⟨n,(follow (b := b) (k := k) handler start.run.ready start.run.kernel done).weaken ?_⟩
    rintro t c ⟨_,last,y,out,mt⟩
    exact .inl (out.endAt mt (start.run.trans last) start.inv.frame nb)
  have first := follow (b := b) (k := k) handler start.run.ready start.run.kernel fill
  suffices ∃ m, Resume.PlanCost e sig Step (17+m) k a
      (fun t c => StatEnd w e sig b l h t c ∨ StatBuffer w e sig b i k a h t c) by
    obtain ⟨m,path⟩ := this
    exact ⟨17+m,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨_,seg1,y,kind,matchY⟩
  obtain ⟨m,call⟩ := Cert.StatKind.copy (kind.transfer matchY) small
  refine ⟨m,(follow (b := b) (k := t) handler seg1.ready seg1.kernel call).weaken ?_⟩
  rintro u d ⟨_,seg2,z,inv,matchZ⟩
  have buf := inv.transfer matchZ
  have run := seg1.trans seg2
  have ctx := start.ctx.after run (statFrame buf.2)
  exact .inr ⟨run,ctx,filesRestricted run ctx.ready.world start.mem,buf⟩

theorem finishPath (start : StatAt w e sig b i l h k a)
    (entry : AllowedEntry i (view h)) (handler : KernelHandler w e sig) :
    ∃ m, Resume.PlanCost e sig Step m k a (StatEnd w e sig b l h) := by
  obtain ⟨n,path⟩ := lookup start handler
  suffices ∃ m, Resume.PlanCost e sig Step (n+m) k a (StatEnd w e sig b l h) by
    obtain ⟨m,plan⟩ := this
    exact ⟨n+m,plan⟩
  apply RunGuardCold.Cost.bindVariable path
  intro t c stage
  rcases stage with done | buf
  · exact ⟨0,.here done⟩
  obtain ⟨len,cert⟩ := copyTrack buf.buffer.1 entry.proc buf.ctx (by decide)
  have copy := bulk (b := b) (k := t) handler buf.ctx.ready buf.run.kernel buf.mem
    (fun zero => (entry.slot zero).elim) cert
  refine ⟨len+1+5,copy.bind ?_⟩
  rintro u d ⟨seg,z,res,mt⟩
  have back := buf.buffer.1.copied buf.buffer.2 res mt.mem mt.pc mt.regs
  have ep := Cert.Copied32.finishStat start.inv back
  refine (follow (b := b) (k := u) handler seg.ready seg.kernel ep).weaken ?_
  rintro v f ⟨_,last,y,out,rel⟩
  have run := ((start.run.trans buf.run).trans seg).trans last
  exact out.endAt rel run (start.inv.frame.trans (copiedFrame back.frame)) back.nonblocking

theorem pathname (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (pc : (view h).pc = 0x204250) (rd : SlotModel.Ready w e h)
    (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost l h (StatEnd w e sig b l h) := by
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · exact ⟨4,by decide,refused ent fresh hd mt pc cap (kernelHandler call.env) rd kc⟩
  have entry := allowedEntry src ent fresh hd mt cap
  obtain ⟨len,pos,path⟩ := front resolve src call pre ent hist fresh hd mt entry pc rd kc hm
  obtain ⟨tail,full⟩ := RunGuardCold.Cost.bindVariable path (S := StatEnd w e sig b l h)
    fun start => finishPath start entry (kernelHandler call.env)
  exact ⟨len+tail,by omega,full⟩

end Kernel.Proofs.Direct.ProcessOutside.Stat
