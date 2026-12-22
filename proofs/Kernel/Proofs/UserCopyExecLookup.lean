import Kernel.Proofs.UserCopyExecStable
import Kernel.Proofs.UserCopyResolveExec
import Kernel.Proofs.AssemblyExecFramedLookup

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.CopyExecLookup [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof => Kernel.Proofs.Direct.CopyGuard.Fs.Proof
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.lookupTailS

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {i : Fin 16}

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {z x y : View}

open Kernel.Proofs.KernelObjects.Ramfs

theorem lookupStageU (handler : KernelHandler w e sig) (sel : Selected w e i a)
    (dma : FlowCert.DmaBacked a.cpu.external) (hm : restricted w a.cpu.external)
    (h : AtResolveUser rs m z) (entry : Direct.Matches z (view a))
    (caller : rs[7] = proc lm i) (cm : CallMem i (view a).ram) (slot : i ≠ 0)
    (cwdOk : (FsRun.Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (KernelObjects.Ramfs.inoParent (view a).ram p).toNat < 256) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (FsRun.Resolve.CallTickS w e sig) cost k a
      (fun l c => FsRun.Resolve.Linked.CallResult w e sig k a 0x123fdb0 0x205039 l c ∧
        Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
        ResolveReturned rs (view c) ∧ LookupIndex (view c) ∧
        Frame (fun p => Inputs p ∧ LookupKeep p) z.ram c.cpu.external) := by
  obtain ⟨cost,pos,plan⟩ := resolveActualPlanU (k := k) handler
    (.ofImage sel.ready sel.image dma) sel.kernel hm h entry caller
    cm.layout cm.tree cm.backed slot cwdOk parents
  refine ⟨cost,pos,plan.weaken ?_⟩
  rintro l c ⟨out,ret⟩
  obtain ⟨next,ready⟩ := out.original.selectedReady sel hm dma (by
    intro v post
    apply post.frame.mono
    intro p hp
    apply lookupOutside h entry
    unfold BootPT.area at hp
    unfold LookupKeep Window
    omega)
  obtain ⟨v,post,mt⟩ := out.result
  refine ⟨out,next,ready.aperture,ret,lookupIndexAt h entry post.original mt,?_⟩
  rintro p ⟨inp,safe⟩
  exact (mt.mem p inp).trans ((post.frame p (lookupOutside h entry safe)).trans (entry.mem p inp))

theorem lookupPlanU (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig)
    (sel : Selected w e i a) (dma : FlowCert.DmaBacked a.cpu.external)
    (hm : restricted w a.cpu.external) (h : AtResolveUser rs m z)
    (entry : Direct.Matches z (view a)) (caller : rs[7] = entryAddr i)
    (cm : CallMem i (view a).ram) (slot : i ≠ 0)
    (cwdOk : (FsRun.Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256)
    (key : inoMode m 2 = 0x8100) (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    ∃ cost, 0 < cost ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (LookupTickS w e sig) cost k a
      (LookupOut w e i rs m) := by
  obtain ⟨cost,pos,run⟩ := lookupStageU (k := k) handler sel dma hm h entry caller cm slot cwdOk parents
  suffices ∃ t, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (LookupTickS w e sig) (cost+t) k a
      (LookupOut w e i rs m) by
    obtain ⟨t,path⟩ := this
    exact ⟨cost+t,by omega,path⟩
  apply CopyGuard.Caller.bindVariable (run.map (Q := LookupTickS w e sig) fun _ _ _ _ _ s => Or.inl s)
  rintro l c ⟨out,selected,back,returned,index,fr⟩
  obtain ⟨model,post,mt⟩ := out.result
  have nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    rw [mt.regs]
    exact post.nonblocking
  have kept := lookupKept h fr
  have saved := lookupRegisters h fr
  rcases Kernel.Proofs.CopyExecLookup.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.lookupTailS
      returned index nb caller (saved.words ret) (lookupMode kept key) with
      ⟨n,v,nonblock,proof⟩ | ⟨n,bound,other,proof⟩
  · have plan := SysTransition.Driver.Framed.followStableU (k := l) (sig := sig) he selected back proof
      (.refl _) (Frame.refl _)
    refine ⟨_,(plan.map (Q := LookupTickS w e sig) fun _ _ _ _ _ s => Or.inr s).weaken ?_⟩
    rintro _ d ⟨s,b,_,_,y,⟨hy,eq⟩,my,st⟩
    exact ⟨s,b.aperture,y,my,st,.inl ⟨v,hy,nonblock,by rw [eq]; exact kept⟩⟩
  · have plan := SysTransition.Driver.Framed.followStableU (k := l) (sig := sig) he selected back proof
      (.refl _) (Frame.refl _)
    obtain ⟨mem,words,pr⟩ := lookupReset (lookupMemory entry cm fr selected) saved selected n
    refine ⟨_,(plan.map (Q := LookupTickS w e sig) fun _ _ _ _ _ s => Or.inr s).weaken ?_⟩
    rintro _ d ⟨s,b,_,_,y,hy,my,st⟩
    refine ⟨s,b.aperture,y,my,st,.inr ⟨n,_,bound,other,hy,?_,?_,words,mem,pr⟩⟩
    · exact memLoad_memStore_of_le _ _ rfl (by decide) _
    · refine Frame.afterWrite _ _ _ kept (by decide) ?_
      rintro p ⟨_,hp⟩ lo hi
      simp only [BitVec.reduceToNat] at lo hi
      exact hp (.inl ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
