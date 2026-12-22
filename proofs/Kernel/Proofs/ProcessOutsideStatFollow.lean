import Kernel.Proofs.ProcessOutsideRule
import Kernel.Proofs.VisitFstatOut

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

open Direct.NetRun.DenialVisit (Widen LeafCert Leaf)
open Direct.Assembly.Slice (TameKernel)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k n : Nat} {i : Fin 16} {o : StepObs}
    {x : View} {Q : View → Prop} {p : Addr}

def Step : Check := fun _ u v _ => Frame Direct.FsRun.Metadata u.cpu.external v.cpu.external

def Bytes (a : Addr) : Prop := HistKept a ∨ Direct.FsRun.Metadata a

omit [Kernel.Proofs.NetworkConfig] in
theorem inputs (a : Addr) (h : Bytes a) : Inputs a :=
  h.elim (SysTransition.History.protectedInput a)
    fun hp => Direct.FsRun.Records.input (Direct.FsRun.TableBytes.records (.inl hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem leaf (proof : Save.Safe.Proof n x Q) : LeafCert Bytes n x Q := by
  have sub : ∀ p, Widen Bytes p → Save.Protected p := by
    rintro p ((hist|metaBytes)|extra)
    · exact .inl (.inl (.inl hist))
    · exact .inr metaBytes
    rcases SysTransition.Driver.Framed.fromGuard extra with guard | words
    · exact .inl (.inl (.inl (.inl (.inl guard))))
    · exact .inl (.inr words)
  exact SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ site =>
    ⟨⟨⟨site.1.original,site.1.mxcsr⟩,site.1.skip⟩,site.2⟩) (proof.mono sub)

theorem original (hit : Leaf Bytes w e sig k a c o) :
    Registry.PC.Avoid.Step HistKept w e sig k a c o := by
  obtain ⟨⟨log,skip⟩,_⟩ := hit
  exact ⟨log.mono (fun _ h => .inl (.inl h)),skip⟩

theorem follow (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (proof : Save.Safe.Proof n (view a) Q) :
    Resume.PlanCost e sig Step n k a (fun l c =>
      Span e sig (KernelChecked w e sig) k a l c ∧ SegEnd w e sig b k a l c ∧
      ∃ z, Q z ∧ Matches z (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) (Widen.input inputs)
    handler rd kc (leaf proof) (.refl _)
  apply (path.history.map (Q := Step) (fun _ _ _ _ _ hit =>
    hit.1.1.frame.mono fun _ hp => .inl (.inr hp))).weaken
  rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => original hit
  exact ⟨hist.map fun _ _ _ _ _ hit => hit.1.kernel,
    SegEnd.ofHistory hist rd post seg keep data,result⟩

def Keep (a : Addr) : Prop := SysTransition.PhysKeep a ∨ Direct.FsRun.Metadata a

omit [Kernel.Proofs.NetworkConfig] in
theorem below (h : Direct.FsRun.Metadata p) : p.toNat < 0x629300 := by
  unfold Direct.FsRun.Metadata Window at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem offStack (p : Addr) (hp : Keep p) : ¬ StackCopy.KStack p := by
  rcases hp with old | data
  · exact SysTransition.phys_kstack p old
  have := below data
  unfold StackCopy.KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem low (p : Addr) (hp : Keep p) : p.toNat < 2^32 := by
  rcases hp with old | data
  · exact old.lt32
  have := below data
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem buffer (j : Nat) (hj : j < (32 : Addr).toNat) :
    ¬ Keep ((0x123fed8 : Addr) + bump j) := by
  intro h
  apply offStack _ h
  unfold StackCopy.KStack
  rw [copy32Nat j hj]
  change j < 32 at hj
  omega

theorem copyTrack {proc va stride ret : Addr} (args : Copy32 proc va stride ret (view c))
    (caller : proc = Transport.proc KernelLinkMap.pinned i)
    (ctx : CopyContext w e i c) (target : ret.toNat < 2^30) :
    ∃ n, SlotModel.HighCert.ATrackC w (i ≠ 0) Keep (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) (n+1) (view c) (Copy32Result i va ret (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw (view c).ram i va 32
  refine ⟨n,?_⟩
  have srcLow := copy32Low ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x123fed8 := by
    simp [Direct.UserCopy.Bulk.user,args.src]
  apply SlotModel.HighCert.ATrackC.journal_outside
  refine run (args.request caller ctx.resident.layout target) ?_ ?_ id (fun _ => copy32Public)
    offStack low buffer (fun _ _ => srcLow.offKey hw) args.outside
  · intro _ _
    rw [src]
    exact srcLow.buffers (fun _ => False) true
  · intro _ _
    exact srcLow.journal fun _ _ _ hit => ⟨rfl,hit⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fillTrack {rs : Direct.ProcessRun.Regs} {m : Ram} {f : BitVec 16}
    (h : FstatFill rs m f x) (w : InitialWorld) (i : Fin 16) :
    SlotModel.HighCert.ATrackX w (i ≠ 0) Keep (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) (Direct.Fill.cost 32) x
      (Direct.Fill.Post 0x123fec0 0x202c62 0x123fed8 32 x) := by
  have c := h.fill
  have hd : Direct.Fill.Caller 0x123fec0 0x202c62 0x123fed8 32 x := by
    refine ⟨c.pc,c.sp,c.arg,c.len,fun _ => ?_,?_,c.disjoint,c.target,c.fetch⟩
    all_goals
      refine ⟨by decide,by decide,fun p l u => .inr (.inl ?_)⟩
      simp only [BitVec.reduceToNat] at l u
      omega
  have sp : x.regs[4] - 8#64 = 0x123fec0 := by rw [c.sp]; rfl
  have stackW : Inside SlotModel.Workspace (x.regs[4] - 8#64) 8 := by
    rw [sp]
    exact stack_ws _ (by decide) (by decide)
  apply SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.Fill.runTameP hd stackW c.area
  · intro j hj
    rw [sp]
    intro hp
    apply offStack _ hp
    unfold StackCopy.KStack
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact buffer

abbrev Raw (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  SysTransition.WithRx (TameKernel.Service (i ≠ 0) Keep
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)

theorem pause (h : SlotModel.HighCert.KernelPauseStep w e sig k a c o) :
    SlotModel.HighCert.StoresAvoid Keep e sig k a := by
  intro q v mem hp
  rcases hp with old | data
  · exact outPause h q v mem old
  have inside := h.high.stores q v mem
  rw [InterruptFrame.inside] at inside
  have := below data
  omega

theorem raw (h : Raw w e sig i k a c o) : OutRaw w e sig i k a c o := by
  obtain ⟨⟨⟨trace,⟨info,avoid⟩,skip,mx⟩,ctrl⟩,rx⟩ := h
  exact ⟨⟨⟨trace,⟨info,fun p v mem hp => avoid p v mem (.inl hp)⟩,skip,mx⟩,ctrl⟩,rx⟩

theorem frame (hw : valid w) (hit : Raw w e sig i k a c o) : Step k a c o := by
  obtain ⟨⟨⟨trace,⟨_,avoid⟩,_,_⟩,_⟩,_⟩ := hit
  have away : SysTransition.StoresAvoid Direct.FsRun.Metadata e sig k a :=
    fun p v mem hp => avoid p v mem (.inr hp)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame trace.replays away
  refine fr.trans (device_frame_on trace.edge ret trace.trace.dma
    (SysTransition.trace_bar trace.trace) ?_)
  intro p hp
  have := below hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem bulk (handler : KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (kc : KernelState a) (hm : restricted w a.cpu.external)
    (root : OutRoot i a)
    (cert : SlotModel.HighCert.ATrackC w (i ≠ 0) Keep (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view a) Q) :
    Resume.PlanCost e sig Step n k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have path : Resume.PlanCost e sig (Raw w e sig i) n k a
      (fun _ => SlotModel.HighCert.KernelResult (fun _ => False) w e a Q) :=
    (SlotModel.HighCert.ATrackC.follow (i := k) cert
      (SlotModel.UserCopy.Bulk.slotStores.protects rd.world true i)
      handler rd kc (.refl _) (.refl _) Direct.HighCert.Policy.none trivial
      (fun p => pause p)).weaken fun h => h.2
  have keep := SysTransition.costCarry
    (H := fun _ z => restricted w z.cpu.external ∧ OutRoot i z)
    (X := RunGuardCold.Fresh.Tick w e sig b) path.history ⟨hm,root⟩ (by
      intro t u v obs _ hit old
      have rich := outPromote (raw hit) old.2
      have trace := hit.1.1.1
      refine ⟨.inr (.inr (outPaired b rd.world rich old.1)),trace.retain old.1,?_⟩
      intro zero v' act
      rw [trace.root] at act
      exact old.2 zero v' act)
  apply (keep.history.map (Q := Step) fun _ _ _ _ _ hit => frame rd.world hit.1).weaken
  rintro l c ⟨body,_,⟨span,_,res⟩,_⟩
  exact outSeg b (span.map (Q := OutRaw w e sig i) fun _ _ _ _ _ hit => raw hit)
    (body.map fun _ _ _ _ _ hit => hit.2) res

end Kernel.Proofs.Direct.ProcessOutside.Stat
