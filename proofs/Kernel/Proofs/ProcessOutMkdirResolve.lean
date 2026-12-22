import Kernel.Proofs.ProcessOutMkdirAllocate
import Kernel.Proofs.ProcessOutRenameResolve

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.SymbolRegions
open SlotModel SlotModel.FsRun SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir
open RunGuardCold.Fresh (SegEnd)
open ProcessRun (Regs)
open ProcessFiles
open Direct.FsRun (Records RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {x : View} {i : Fin 16}
  {m r s : Ram} {rs : Regs}

private theorem stack {a : Addr} {n : Nat} {v : BitVec n}
    (fr : Frame Records m r) (lo : 0x123fec0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x123fee8) :
    Frame Records m (memStore r a v) := by
  refine Frame.afterWrite _ _ _ fr (by omega) ?_
  intro p hp l _
  unfold Records at hp
  omega

theorem selected {p : Nat} (hr : MkdirResolved i rs m x)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (record : Signed.CreatedFrom i rs x s) (pos : 0 < p) (free : inoId s p = 0) :
    4 ≤ p ∧ 3 ≤ parentWord s := by
  obtain ⟨d,hd,_,_,pass,_,rfl⟩ := record
  have before : Frame Records m x.ram := by
    apply hr.frame.mono
    intro q h
    refine ⟨h.input,?_⟩
    unfold Records at h
    unfold pathScratch Window
    omega
  have parent : Frame Records m (parentRam x.ram d) := stack before (by decide) (by decide)
  have saved : Frame Records m (uidRam i (parentRam x.ram d)) :=
    stack parent (by decide) (by decide)
  have written : Frame Records m (modeRam (uidRam i (parentRam x.ram d)) rs[2]) :=
    stack saved (by decide) (by decide)
  have now := old.frame written
  refine ⟨now.dir.fresh now.boot.key pos free,mkdirSafe i (old.frame parent).boot.key _ ?_ hd pass⟩
  have area : Inside Records (ProcessRun.fieldAddr i 700) 4 := by
    unfold Inside
    rw [ProcessRun.field_nat i (by decide)]
    exact ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩
  unfold callerUid
  rw [parent.load (n := 32) area]
  exact uid

variable [Kernel.Proofs.NetworkConfig]

theorem decidePath (clear : ClearFrames) (hr : MkdirResolved i rs m x)
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (ks : KernelState a)
    (hm : restricted w a.cpu.external) (mt : Matches x (view a)) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Surviving e sig k a l c) := by
  obtain ⟨n,plan⟩ :=
    Kernel.Proofs.OutMkdirScan.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed.route hr
  have path := records (k := k) base handler rd.toReady ks hm mt plan
  suffices ∃ r, Resume.PlanCost e sig (Step w e sig) (n+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Surviving e sig k a l c) by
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
      fun _ hi _ => whole frames hi⟩⟩
  · have nb : v ≠ 0x4000000000000000 := by intro eq; rw [eq] at neg; contradiction
    exact ⟨0,.here ⟨first,resultActual (resultF ret nb prep.effect) rel,
      fun _ hi _ => whole frames hi⟩⟩
  obtain ⟨lo,safe⟩ := selected hr old uid record pos free
  obtain ⟨r,tail⟩ := allocate (k := j) clear fill rel lo hi free safe par prep.exit base handler
    (pathHighReady rd first) first.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro l c ⟨last,result,unchanged⟩
  exact ⟨first.trans last,resultBefore result prep.effect,
    fun q hq live => (whole frames hq).trans (unchanged q hq live)⟩

theorem lookup (clear : ClearFrames) (resolve : ResolvePrefix)
    (hc : MkdirCall i rs m x) (mt : Matches x (view a))
    (old : RuntimeTables w m) (uid : callerUid i m ≠ 0)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (base : PlatformState)
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Surviving e sig k a l c) := by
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
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Surviving e sig k a l c) by
    obtain ⟨r,run⟩ := this
    exact ⟨n+r,run⟩
  apply RunGuardCold.Cost.bindVariable path
  rintro j b ⟨hist,_,linked⟩
  have frames := hist.map (Q := FrameStep Direct.FsRun.Metadata) fun _ _ _ _ _ hit => hit.2
  have res := linked.original
  have seg := FamilyFiles.resolveSegEnd base inputs.ready.world hm res
  obtain ⟨y,post,same⟩ := res.result
  have resolved := hc.resolved mt word post
  obtain ⟨r,tail⟩ := decidePath (k := j) clear resolved old uid base handler
    (pathHighReady inputs.ready seg) res.kernel res.memory same
  refine ⟨r,tail.weaken ?_⟩
  rintro l c ⟨last,result,unchanged⟩
  exact ⟨seg.trans last,result,
    fun q hq live => (metadataSpan frames hq).trans (unchanged q hq live)⟩

end Kernel.Proofs.Direct.ProcessOutside.Mkdir
