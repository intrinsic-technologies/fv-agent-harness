import Kernel.Proofs.FamilyFilesStatBody
import Kernel.Proofs.NicAdminMacCopySEntry
import Kernel.Proofs.NicAdminMacFollowSlot
import Kernel.Proofs.FamilyPathsResolveCallerSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep WithRx PhysKeep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def VTick (B : Check) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) : Check :=
  fun t x y o => B t x y o ∧ RunGuardCold.StrongParkTick w e sig base t x y o

def OutStepS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun k a c o => OutStep w e sig i k a c o ∧ i ≠ 0 ∧
    HighCert.SlotEdgeK (i ≠ 0) (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig k a c o

def VStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun t u v obs => Direct.NetRun.DenialVisit.Leaf HistKept w e sig t u v obs ∨
    Resolve.CallTickS w e sig t u v obs ∨ OutStepS w e sig i t u v obs

abbrev VStatTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (b : PlatformState) := VTick (VStep w e sig i) w e sig b

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base b a h c : PlatformState} {j k l t n nr : Nat} {i : Fin 16} {ip : Addr}
    {x y : View} {Q : View → Prop} {R : Resume.Post} {o : StepObs}

theorem VTick.tickOf (hit : VTick B w e sig base t a c o) : TickOf B w e sig base t a c o :=
  .inr (.inr hit)

theorem VTick.tick (hit : VTick B w e sig base t a c o) :
    RunGuardCold.Fresh.Tick w e sig base t a c o :=
  (VTick.tickOf hit).tick

theorem vFollowLeaf (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (sub : ∀ {t u v obs}, Direct.NetRun.DenialVisit.Leaf HistKept w e sig t u v obs → B t u v obs)
    (proof : SysTransition.Driver.Framed.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a (fun l c =>
      Span e sig (KernelChecked w e sig) k a l c ∧ SegEnd w e sig base k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k)
    (Widen.input SysTransition.History.protectedInput) handler rd kc (fileLeaf proof) (.refl _)
  refine (path.history.map (Q := VTick B w e sig base) ?_).weaken ?_
  · intro t u v obs _ hit
    have tick : RunGuardCold.Fresh.Tick w e sig base t u v obs := .inr (.inl (leafHistory hit))
    exact ⟨sub hit,tick.park rd.world,tick.strong.2⟩
  · rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
    have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
      fun _ _ _ _ _ hit => leafHistory hit
    exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
      SegEnd.ofHistory hist rd post seg keep data,result⟩

theorem vResolveS (hw : valid w) (hm : restricted w a.cpu.external)
    (sub : ∀ {t x y o}, Resolve.CallTickS w e sig t x y o → B t x y o)
    (path : Resume.PlanCost e sig (Resolve.CallTickS w e sig) n k a R) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a R := by
  have keep := SysTransition.costCarry (H := fun _ z => restricted w z.cpu.external)
    (X := RunGuardCold.Fresh.Tick w e sig base) path hm (by
      intro t x y o _ hit old
      rcases (Resolve.CallTickS.toX hit).original with cp | walk
      · exact ⟨copyFreshTick base hw cp old,cp.1.1.retain old⟩
      · exact ⟨walkFreshTick base hw walk,
          old.frame (walk.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))⟩)
  exact (keep.map (Q := VTick B w e sig base) fun _ _ _ _ _ hit =>
    ⟨sub hit.1,hit.2.park hw,hit.2.strong.2⟩).weaken fun h => h.1

theorem statResolveS (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : StatCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost t c
      (Resolve.CallResult w e sig t c 0x123fe10 0x204282) := by
  refine Resolve.resolvePlanS handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out.outputs (by decide) inputs.cwd inputs.parents
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

theorem vOutPlan (handler : KernelHandler w e sig)
    (rd : HighCert.Ready w e a) (kc : KernelState a) (hm : restricted w a.cpu.external)
    (root : OutRoot i a)
    (sub : ∀ {t u v obs}, OutStep w e sig i t u v obs → B t u v obs)
    (cert : HighCert.ATrackC w (i ≠ 0) PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) n (view a) Q) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a (fun l c =>
      SegEnd w e sig base k a l c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have path : Resume.PlanCost e sig (OutRaw w e sig i) n k a
      (fun _ => HighCert.KernelResult (fun _ => False) w e a Q) :=
    (HighCert.ATrackC.follow (i := k) cert (UserCopy.Bulk.slotStores.protects rd.world true i)
      handler rd kc (.refl _) (.refl _) Direct.HighCert.Policy.none trivial
      (fun p => outPause p)).weaken fun h => h.2
  have keep := SysTransition.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := VTick B w e sig base) path.history ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have rich := outPromote hit old.2
      have trace := hit.1.1.1
      refine ⟨⟨sub rich,outPaired base rd.world rich old.1⟩,trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  refine (keep.map (Q := VTick B w e sig base) fun _ _ _ _ _ hit => hit.2).history.weaken ?_
  rintro l c ⟨body,_,⟨raw,_,res⟩,_⟩
  exact outSeg base raw (body.map fun _ _ _ _ _ hit => VTick.tick hit) res

omit [Kernel.Proofs.NetworkConfig] in
theorem copy32Service (k : Nat) (hk : k < (32 : Addr).toNat) :
    ¬ (c6iMetalLayout.slotRange 0).contains ((0x123fed8 : Addr) + bump k) := by
  intro hit
  have lo := Kernel.Proofs.Direct.UserCopy.Bulk.slot_high hit
  rw [copy32Nat k hk] at lo
  have h32 : (32 : Addr).toNat = 32 := rfl
  rw [h32] at hk
  omega

theorem copy32TrackS {proc va stride ret : Addr} (a : Copy32 proc va stride ret (view c))
    (caller : proc = Transport.proc KernelLinkMap.pinned i)
    (ctx : CopyContext w e i c) (target : ret.toNat < 2^30) :
    ∃ n, HighCert.ATrackS w (i ≠ 0) PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) (view c) (Copy32Result i va ret (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨n,run⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry
      hw (view c).ram i va 32
  refine ⟨n,?_⟩
  have low := copy32Low ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x123fed8 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  apply HighCert.ATrackS.journal_outside
  refine run (a.request caller ctx.resident.layout target) ?_ ?_ id (fun _ => copy32Service)
    SysTransition.phys_kstack (fun _ hp => hp.lt32) copy32Free (fun _ _ => low.offKey hw) a.outside
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩

theorem vOutPlanS (handler : KernelHandler w e sig)
    (rd : HighCert.Ready w e a) (kc : KernelState a) (hm : restricted w a.cpu.external)
    (ne : i ≠ 0)
    (sub : ∀ {t u v obs}, OutStepS w e sig i t u v obs → B t u v obs)
    (cert : HighCert.ATrackS w (i ≠ 0) PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) n (view a) Q) :
    Resume.PlanCost e sig (VTick B w e sig base) n k a (fun l c =>
      SegEnd w e sig base k a l c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have root : OutRoot i a := fun zero => (ne zero).elim
  have path := (HighCert.ATrackS.follow (i := k) cert
    (UserCopy.Bulk.slotStores.protects rd.world true i)
    handler rd kc (.refl _) (.refl _) Direct.HighCert.Policy.none trivial
    (fun p => outPause p)).weaken fun h => h.2
  have keep := SysTransition.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := VTick B w e sig base) path.history ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have raw : OutRaw w e sig i t u v obs := ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩
      have rich := outPromote raw old.2
      have trace := hit.1.1.1
      refine ⟨⟨sub ⟨rich,ne,HighCert.slotEdgeK_of hit⟩,outPaired base rd.world rich old.1⟩,
        trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  refine (keep.map (Q := VTick B w e sig base) fun _ _ _ _ _ hit => hit.2).history.weaken ?_
  rintro l c ⟨body,_,⟨raw,_,res⟩,_⟩
  exact outSeg base (raw.map fun _ _ _ _ _ hit => ⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩)
    (body.map fun _ _ _ _ _ hit => VTick.tick hit) res

theorem vStatFront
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
      (StatAt w e sig b i l h) := by
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := vFollowLeaf (B := VStep w e sig i) (base := b) (k := l) handler rd kc
    (fun hit => .inl hit) (AvoidCert.atPc pc
      (statCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (14+m) l h
      (StatAt w e sig b i l h) by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable front
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨p,_,resolve⟩ := statResolveS (t := t) handler entry out inputs first.kernel hc
  have middle := vResolveS (B := VStep w e sig i) (base := b) rd.world hc
    (fun hit => .inr (.inl hit)) resolve
  refine ⟨p,middle.weaken ?_⟩
  intro u d result
  have second := resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  have fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view c).ram (view d).ram :=
    fun p hp => (ready.frame p hp).trans (out.frame p hp).symm
  exact ⟨first.trans second,inputs.context.after second fr,result.memory,ready⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
