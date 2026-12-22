import Kernel.Proofs.ProcessExecValidateElfTrack
import Kernel.Proofs.ProcessExecValidateVectors

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation
open Direct.ProcessFiles
open Direct.ProcessFiles.Exec.Validation (Preserves)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 16} {z : View} {rs : Direct.ProcessRun.Regs} {m : Ram}

theorem physical (sel : SlotModel.Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (mt : Direct.HighCert.Matches (fun _ => False) z (view b))
    (fr : Frame (Resume.StableByte w) z.ram b.cpu.external)
    (at' : SlotModel.ProcessRun.ExecPre.AtValidate rs m n z)
    (src : ∀ y : View, y.ram = z.ram → SlotModel.FsRun.Read.Source w y n)
    (size : elfSrcSize z.ram 0x123fec0 = KernelObjects.Ramfs.inoSize z.ram n) :
    Ordinary.Cost e sig (Preserves (Assembly.Slice.SlotTameS i SlotModel.HighCert.physKeep w e sig))
      (ProcRecovery.Validate.validateCost z n) k b (fun _ c =>
        HighCert.KernelResult (fun _ => False) w e b (ProcRecovery.Validate.ExecReturned rs z) c ∧
        SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external) := by
  have start := HighCert.Ready.ofImage sel.ready sel.image dma
  have kf := ProcRecovery.Load.mapPhys_fit i
  have back : Direct.Present z.ram := fun p hp => by
    rw [← mt.mem p (Direct.HighCert.Support.inputs _ hp)]; exact sel.ready.present p hp
  have proof := Kernel.Proofs.ExecValidationReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.ProcRecovery.Validate.validateExecS
    (P := fun _ => True) (K := Wide SlotModel.HighCert.physKeep)
    (D := fun _ => False) (i := i) sel.ready.world (wideStack kf.stack)
    (fun _ hk => by
      rcases hk with old | md
      · exact SlotModel.HighCert.physKeep_off_elf old
      unfold Direct.FsRun.Metadata Window at md
      omega) at' src size back
  have plan := HighCert.FileTrack.follow (i := k) (sig := sig) proof
    (UserCopy.Bulk.slotStores.protects sel.ready.world true i) (kernelHandler he) start sel.kernel
    mt fr Direct.HighCert.Policy.none trivial
    (fun st => widePause st (fun q v mem hq => kf.nmi q hq (ProcessRun.Family.pauseStores st q v mem)))
  have framed := Ordinary.Cost.map plan
    (Q := Preserves (Assembly.Slice.SlotTameS i SlotModel.HighCert.physKeep w e sig))
    fun _ _ _ _ _ hit => preserve sel.ready.world (slotOffPool i) hit
  refine Ordinary.Cost.weaken (Ordinary.Cost.history framed) ?_
  rintro l c ⟨span,_,_,out⟩
  have checked := span.map (Q := HighCert.KernelSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ hit =>
      let old := Assembly.Slice.SlotTameS.old hit.1
      ⟨old.1.1,old.1.2.1.1.1⟩
  obtain ⟨ready,state,keep,data,y,post,my,last⟩ := out
  have image : UserState.Image c.cpu.external := by
    apply ready.toReady.image sel.image
    intro p hp
    have stable := Direct.Inputs.stable sel.ready.world (Direct.Inputs.tables hp)
    have kept : ProcRecovery.Validate.ExecKeep p := by
      left
      unfold SlotModel.ProcessRun.ExecPre.ExecPreScratch Window
      unfold BootPT.area at hp
      omega
    exact (last p stable).trans ((post.frame p kept).trans (fr p stable).symm)
  exact ⟨⟨ready,state,keep,data,y,post,my,last⟩,
    HighCert.KernelSecure.selected checked sel ready.toReady state keep data image,ready.aperture⟩

end Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation

namespace Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (execStack)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n : Nat} {i : Fin 16} {u z y : View} {m : Ram}

theorem carry {R : Resume.Post} (mem : restricted w a.cpu.external)
    (sel : SlotModel.Selected w e i a) (slot : i ≠ 0)
    (run : Ordinary.Cost e sig
      (Preserves (Assembly.Slice.SlotTameS i SlotModel.HighCert.physKeep w e sig)) n k a R) :
    Ordinary.Cost e sig (Preserves (PreCheckS i w e sig)) n k a R := by
  have carried := Ordinary.Cost.mapState
    (Q := Preserves (PreCheckS i w e sig))
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    run ⟨mem,sel.root⟩ (by
      rintro _ _ _ _ _ ⟨hit,frames⟩ cur
      have chk := hit.1.1.1
      exact ⟨⟨.inr ⟨slot,hit,chk.modelReplay cur.1,cur.2⟩,frames⟩,
        chk.retain cur.1,chk.root.trans cur.2⟩)
  exact Ordinary.Cost.weaken carried fun out => out.1

theorem after (he : EnvValid c6iMetalLayout e)
    (route : ExecRoute i (view a) u) (sel : SlotModel.Selected w e i c)
    (back : FlowCert.DmaBacked c.cpu.external)
    (small : n < 256) (other : n ≠ 2) (h : AtValidate u.regs m n z)
    (args : ExecArgs m) (fr : Frame PreKept (execStack u.regs u.ram) m)
    (out : Direct.ProcRecovery.Validate.ExecReturned u.regs z y) (mt : Direct.Matches y (view c))
    (stable : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    Resume.PlanCost e sig (SlotModel.HighCert.ExecValidation.Tick w e sig) 3 k c (Decision w e i u) := by
  have kept := validateKept h out fr
  rcases out.result with ok | refused
  · refine (SlotModel.HighCert.ExecValidation.segment he sel back
      (SlotModel.HighCert.ExecValidation.Sites.validateOk out.returned ok) mt stable).weaken ?_
    rintro _ _ ⟨next,dma,x,cut,mx,_⟩
    obtain ⟨ready,src⟩ := cutActual route cut kept (validateArgs h out args)
      (out.valid ok) (validateSourceKept small h out) mx
    rw [← cut.ram] at kept
    exact ⟨next,dma,.inr ⟨ready,⟨n,src,other⟩,kept.trans (mx.mem.mono fun _ hp => hp.1)⟩⟩
  · have nz : y.regs[0] ≠ 0 := by rw [refused]; decide
    have saved := (savedOfKept kept).words (routeCaller route).2
    refine (SlotModel.HighCert.ExecValidation.segment he sel back
      (SlotModel.HighCert.ExecValidation.Sites.validateFailK out.returned nz saved)
      mt stable).weaken ?_
    rintro _ _ ⟨next,dma,x,⟨fail,eq,_⟩,mx,_⟩
    exact ⟨next,dma,.inl ⟨x,_,mx,fail,by rw [refused]; decide,
      by rw [refused]; decide,by rw [eq]; exact kept⟩⟩

theorem elf : Elf := by
  intro w e sig i a u k c hw he slot route tabs mem pool source
  obtain ⟨sel,back,z,mt,stable,n,m,small,other,h,args,fr⟩ := source
  have full : HighCopy.PoolBacked z.ram := by
    intro p hp
    change (peek z.ram p).isSome = true
    rw [← stable p (pool_stable hw hp)]
    exact pool p hp
  obtain ⟨src,size⟩ := validatorSource hw tabs full fr small other h
  have high := LoaderBoundary.Matches.toHigh hw (.ofStable hw mt stable) stable
  have run := SlotModel.HighCert.ExecValidation.physical (k := k) (sig := sig)
    sel he back high stable h src size
  refine ⟨_,Ordinary.Cost.bind (m := 3) (carry mem sel slot run) ?_⟩
  rintro l d ⟨⟨_,_,_,_,y,out,my,sy⟩,next,dma⟩
  exact (after (k := l) (sig := sig) he route next dma small other h args fr out
    my.direct sy).map fun _ _ _ _ _ step => ⟨⟨.inl step.1.1,step.1.2⟩,step.2⟩

end Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
