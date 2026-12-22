import Kernel.Proofs.ProcessExecValidateTracks

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.ExecValidationSites [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Proof,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedConst =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.protectedConst,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.protectedGlobal =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.protectedGlobal,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.protectedGlobal =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.protectedGlobal
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.argvNull
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.argvStartR
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.loopCallR
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.ptrEnd
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.ptrFaultK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.ptrStrCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.ptrTooManyK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.strFaultK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.strFullK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.ArgvFramed.strNextData
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envLoopCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envPtrEnd
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envPtrFaultK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envPtrStrCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envStrFaultK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envStrFullK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envStrNextData
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envTooManyK
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envpNull
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.EnvFramed.envpStart
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed.sourceCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed.validateOk
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed.validateFailK

namespace Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SysTransition.Driver.Framed.ExecValidation (Proof followStable)
open Direct.ProcessFiles
open Direct.ProcessFiles.Exec.Validation (Preserves)
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n j : Nat} {z : View} {a : PlatformState} {i : Fin 16} {Q : View → Prop}

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => Preserves (ExecTickS w e sig) k b c o ∧ b.cpu.RIP ≠ 0x200cae

theorem segment (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : Proof n z Q)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external) :
    Resume.PlanCost e sig (Tick w e sig) n j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ y, Q y ∧ Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have path := followStable (k := j) (sig := sig) he sel back proof mt stable
  refine Ordinary.Cost.weaken (Ordinary.Cost.map path (Q := Preserves (ExecTickS w e sig))
    fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2⟩) ?_
  rintro _ _ ⟨sel',ready,_,_,y,hy,my,sy⟩
  exact ⟨sel',ready.aperture,y,hy,my,sy⟩

theorem ptrStage {va ret : Addr} (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (handler : KernelHandler w e sig) (slot : i ≠ 0) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : Proof n z Q)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external)
    (facts : ∀ x, Q x → ProcessRun.ExecPre.PtrCall i va ret x) :
    ∃ n', Resume.PlanCost e sig (Tick w e sig) n' j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have part := Ordinary.Cost.map (Q := Preserves (ExecTickS w e sig))
    (followStable (k := j) (sig := sig) he sel back proof mt stable)
    fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2⟩
  obtain ⟨d,path⟩ := Ordinary.Cost.bindVariable (S := fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) part (by
    rintro l b ⟨next,ready,_,_,x,hx,mx,sx⟩
    obtain ⟨m,run⟩ := pointer (k := l) hw (facts x hx) slot handler ready next.kernel
      (SysTransition.History.stableMatch hw mx sx) sx
    refine ⟨m,Ordinary.Cost.weaken (Ordinary.Cost.map (Ordinary.Cost.history run) (Q := Preserves (ExecTickS w e sig))
      fun _ _ _ _ _ hit => ⟨.inr (.inl hit.1),hit.2⟩) ?_⟩
    rintro _ _ ⟨trace,_,out⟩
    have post := out.selectedCopy (trace.map fun _ _ _ _ _ h => ExecPtrTickS.old h.1)
      next sx (fun _ r => ProcessRun.ExecPre.ptrBootFrame r)
    obtain ⟨rd,_,_,_,y,r,my,sy⟩ := out
    exact ⟨post,rd.aperture,x,y,hx,r,my,sy⟩)
  exact ⟨n+d,path⟩

theorem strStage {ret L : Addr} (he : EnvValid c6iMetalLayout e)
    (handler : KernelHandler w e sig) (slot : i ≠ 0) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : Proof n z Q)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external)
    (len : L.toNat ≤ 0x1000)
    (facts : ∀ x, Q x → UserCopy.Str.Caller i 0x123fe60 ret x ∧ x.regs[6] = L + 0x210b20 ∧
      x.regs[1] = 0x1000 - L) :
    ∃ n', Resume.PlanCost e sig (Tick w e sig) n' j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Str.Post i 0x123fe60 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have part := Ordinary.Cost.map (Q := Preserves (ExecTickS w e sig))
    (followStable (k := j) (sig := sig) he sel back proof mt stable)
    fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2⟩
  obtain ⟨d,path⟩ := Ordinary.Cost.bindVariable (S := fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Str.Post i 0x123fe60 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) part (by
    rintro l b ⟨next,ready,_,_,x,hx,mx,sx⟩
    obtain ⟨call,dst,room⟩ := facts x hx
    obtain ⟨m,run⟩ := copyString (k := l) handler ready next.kernel
      (SysTransition.History.stableMatch next.ready.world mx sx) sx call slot dst room len
    refine ⟨m,Ordinary.Cost.weaken (Ordinary.Cost.map (Ordinary.Cost.history run) (Q := Preserves (ExecTickS w e sig))
      fun _ _ _ _ _ hit => ⟨.inr (.inr (.inl hit.1)),hit.2⟩) ?_⟩
    rintro _ _ ⟨trace,_,out⟩
    have post := out.selectedCopy (trace.map (Q := FsRun.Resolve.CopyTickX w e sig)
      fun _ _ _ _ _ h => h.1.1) next sx (fun _ p => ProcessRun.ExecPre.strBootFrame p dst room len)
    obtain ⟨rd,_,_,_,y,r,my,sy⟩ := out
    exact ⟨post,rd.aperture,x,y,hx,r,my,sy⟩)
  exact ⟨n+d,path⟩

end Kernel.Proofs.Direct.SlotModel.HighCert.ExecValidation
