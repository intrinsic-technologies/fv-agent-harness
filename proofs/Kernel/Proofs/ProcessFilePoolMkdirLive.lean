import Kernel.Proofs.ProcessFilePoolWalk

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir.Pool
open Direct.ProcessFilePool (ProtectLive)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.SymbolRegions
open SlotModel SlotModel.FsRun SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir
open RunGuardCold.Fresh (SegEnd)
open ProcessRun (Regs)
open ProcessFiles
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.FsRun.FamilyFiles (AllowedEntry resolveInputs)
open RunGuardCold.Fresh (HistKept EndAt)
open Direct.FsRun (Records RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {x : View} {i : Fin 16}
  {m r s : Ram} {rs : Regs}

theorem stable {l : Nat} {c : PlatformState}
    (fr : Span e sig (FrameStep Records) k a l c) : ProtectLive e sig k a l c :=
  fun u _ => whole fr u.isLt

variable [Kernel.Proofs.NetworkConfig]

theorem allocate {i : Nat} (clear : ClearFrames) (h : MkdirFill m i x) (mt : Matches x (view a))
    (lo : 4 ≤ i) (hi : i < 256) (free : inoId m i = 0)
    (safe : 3 ≤ parentWord m) (par : mkdirParentOk m) (ex : MkdirExit rs m)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ ProtectLive e sig k a l c) := by
  have zero : Direct.Fill.value (view a) = 0 := by
    unfold Direct.Fill.value
    rw [mt.regs]
    exact h.value
  have vacant : inoId (view a).ram i = 0 := by
    have := inodeAddr_bounds hi
    have area : Inside Inputs (inodeAddr i) 8 :=
      ⟨by omega,by omega,fun p l u => Direct.FsRun.Records.input ⟨by omega,by omega⟩⟩
    unfold inoId
    rw [mt.mem.load (n := 64) area,h.ram,
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact free
  have plan := clear (k := k) handler rd ks (h.actual mt) (by decide) (by decide) zero lo hi vacant
  have start := copy base rd.world hm plan
  suffices ∃ r, Resume.PlanCost e sig (Step w e sig) (Direct.Fill.cost 8296+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ ProtectLive e sig k a l c) by
    obtain ⟨r,run⟩ := this
    exact ⟨Direct.Fill.cost 8296+r,run⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro j b ⟨first,mem,frames,y,post,rel⟩
  obtain ⟨r,rest⟩ := finish (k := j) (h.cleared mt post) rel lo hi free safe par ex
    base handler first.ready first.kernel mem
  refine ⟨r,rest.weaken ?_⟩
  rintro t d ⟨last,out,_,after⟩
  refine ⟨first.trans last,out,?_⟩
  intro u live
  have ne : u.val ≠ i := by
    intro eq
    rcases live with root | nz
    · rw [root] at eq
      change 0 = i at eq
      omega
    rw [generation_read,eq] at nz
    exact nz vacant
  exact another (frames.trans after) hi u.isLt ne

theorem decidePath (clear : ClearFrames) (hr : MkdirResolved i rs m x)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ ProtectLive e sig k a l c) := by
  obtain ⟨n,plan⟩ :=
    Kernel.Proofs.OutMkdirScan.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed.route hr
  have path := records (k := k) base handler rd.toReady ks hm mt plan
  suffices ∃ r, Resume.PlanCost e sig (Step w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ ProtectLive e sig k a l c) by
    obtain ⟨r,run⟩ := this
    exact ⟨n+r,run⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro j b ⟨_,first,mem,frames,y,stop,rel⟩
  rcases stop with ⟨v,early,ret⟩ |
    ⟨_,⟨s,v,prep,ret,neg,_,_⟩ | ⟨s,p,prep,par,pos,hi,free,fill,record⟩⟩
  · have nb : v ≠ 0x4000000000000000 := by
      rcases early with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
      · exact hr.nonblocking
      · decide
    exact ⟨0,.here ⟨first,resultActual (resultF ret nb (effectScratch hr.frame)) rel,
      Pool.stable frames⟩⟩
  · have nb : v ≠ 0x4000000000000000 := by intro eq; rw [eq] at neg; contradiction
    exact ⟨0,.here ⟨first,resultActual (resultF ret nb prep.effect) rel,
      Pool.stable frames⟩⟩
  obtain ⟨lo,safe⟩ := selected hr old uid record pos free
  obtain ⟨r,tail⟩ := Pool.allocate (k := j) clear fill rel lo hi free safe par prep.exit base handler
    (pathHighReady rd first) first.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro l c ⟨last,result,unchanged⟩
  exact ⟨first.trans last,resultBefore result prep.effect,
    (Pool.stable frames).trans unchanged⟩

theorem lookup (clear : ClearFrames) (resolve : ResolvePrefix)
    (hc : MkdirCall i rs m x) (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ ProtectLive e sig k a l c) := by
  obtain ⟨n,_,pre⟩ : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ResolveTick w e sig) cost k a
      (Resolve.Linked.CallResult w e sig k a 0x123fe00 0x204628) := by
    refine resolve handler inputs.ready ks hm (mt.pc.trans hc.pc)
      (by rw [mt.regs]; exact hc.sp) ⟨by decide,by decide⟩ (hc.fetch mt)
      (by rw [mt.regs]; exact hc.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
      ?_ (hc.outputs mt) (by decide) inputs.cwd inputs.parents
    · rw [mt.regs,hc.path]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,hc.name,hc.path]
      decide
  have path := pre.history.map (Q := Step w e sig) fun _ _ _ _ _ hit =>
    ⟨Update.of_agree (MetaAgree.of_agreeOn (reads := ramfsInvSupport)
      (Direct.FsRun.metadata_agreement hit.2) (by simp [ramfsInvSupport])),hit.1⟩
  suffices ∃ r, Resume.PlanCost e sig (Step w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ ProtectLive e sig k a l c) by
    obtain ⟨r,run⟩ := this
    exact ⟨n+r,run⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro j b ⟨hist,_,linked⟩
  have frames := hist.map (Q := FrameStep Direct.FsRun.Metadata) fun _ _ _ _ _ hit => hit.2
  have res := linked.original
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  obtain ⟨y,post,same⟩ := res.result
  have resolved := hc.resolved mt word post
  obtain ⟨r,tail⟩ := Pool.decidePath (k := j) clear resolved old uid base handler
    (pathHighReady inputs.ready seg) res.kernel res.memory same
  refine ⟨r,tail.weaken ?_⟩
  rintro l c ⟨last,result,unchanged⟩
  exact ⟨seg.trans last,result,
    ProtectLive.trans (fun u _ => metadataSpan frames u.isLt) unchanged⟩

theorem body {b h : PlatformState} {j l n : Nat} {ip : Addr} {y : View}
    (clear : ClearFrames) (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 12 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) (17+cost) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      ProtectLive e sig l h t c) := by
  have initial : Direct.FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => hp.input)
  have tables : Frame Direct.FsRun.TableBytes a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp =>
      ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have old := initial.fields tables fun p lo hi _ =>
    rd.present p (Direct.FsRun.Records.input ⟨by omega,by omega⟩)
  have pc : (view h).pc = 0x2045f0 := mt.pc.trans hd.pc
  have handler : SlotModel.KernelHandler w e sig := SlotModel.kernelHandler call.env
  have first := records (k := l) b handler rd kc hm (.refl _) (LoaderBoundary.AvoidCert.atPc pc
    (Kernel.Proofs.OutMkdirScan.Kernel.Proofs.PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter
      (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,frames,z,out,rel⟩
  have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := Pool.lookup (k := t) clear resolve out rel old entry.uid entry.ret b handler
    inputs front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,unchanged⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,
    (Pool.stable frames).trans unchanged⟩

end Kernel.Proofs.Direct.ProcessOutside.Mkdir.Pool
