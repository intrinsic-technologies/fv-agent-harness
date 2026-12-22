import Kernel.Proofs.AssemblyExecInput
import Kernel.Proofs.FamilyExecSlotStable
import Kernel.Proofs.FamilyExecSlotStart
import Kernel.Proofs.FamilyExecSlotLookup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Assembly.Slice (ExecClosed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {b a : PlatformState} {j k : Nat} {i : Fin 16} {ip : Addr} {x u : View}

theorem resolveStartPlanS (he : EnvValid c6iMetalLayout e)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (back : FlowCert.DmaBacked a.cpu.external) (nr : regRax (traceWith e sig b j).cpu = 23)
    (cap : ¬ ExecClosed i (traceWith e sig b) j) :
    Resume.PlanCost e sig (SysTransition.Driver.Framed.Step w e sig) 210 k a (fun _ c =>
      Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ u z, ExecRoute i (view a) u ∧ u.regs[7] = entryAddr i ∧
        memLoad u.ram 0x123ff18 64 = 0x200cae ∧ AtResolveUser u.regs u.ram z ∧
        Direct.Matches z (view c) ∧ Frame (Resume.StableByte w) z.ram c.cpu.external) := by
  have proof := resolveStartS ent.origin nr cap
  apply (SysTransition.Driver.Framed.followStable (k := k) (sig := sig) he ent.selected back
    proof (.refl _) (.refl _)).history.weaken
  rintro l c ⟨path,_,sel,_,_,_,z,⟨u,route,start⟩,mt,fr⟩
  obtain ⟨caller,ret⟩ := routeCaller route
  exact ⟨sel,SysTransition.History.Step.dmaBacked (SysTransition.Driver.Framed.Step.path path) back,u,z,route,caller,ret,start,mt,fr⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {i : Fin 16}

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {z x y : View}

variable {d : PlatformState} {r : Ram}

open Kernel.Proofs.KernelObjects.Ramfs

def LookupTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a c o => FsRun.Resolve.CallTickS w e sig j a c o ∨ SysTransition.Driver.Framed.Step w e sig j a c o

theorem lookupPlanS (he : EnvValid c6iMetalLayout e) (handler : KernelHandler w e sig)
    (sel : Selected w e i a) (dma : FlowCert.DmaBacked a.cpu.external)
    (hm : restricted w a.cpu.external) (h : AtResolveUser rs m z)
    (entry : Direct.Matches z (view a)) (caller : rs[7] = entryAddr i)
    (cm : CallMem i (view a).ram) (slot : i ≠ 0)
    (cwdOk : (FsRun.Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent (view a).ram p).toNat < 256)
    (key : inoMode m 2 = 0x8100) (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (LookupTickS w e sig) cost k a
      (LookupOut w e i rs m) := by
  obtain ⟨cost,pos,run⟩ := lookupStage (k := k) handler sel dma hm h entry caller cm slot cwdOk parents
  suffices ∃ t, Resume.PlanCost e sig (LookupTickS w e sig) (cost+t) k a
      (LookupOut w e i rs m) by
    obtain ⟨t,path⟩ := this
    exact ⟨cost+t,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable (run.map (Q := LookupTickS w e sig) fun _ _ _ _ _ s => Or.inl s)
  rintro l c ⟨out,selected,back,returned,index,fr⟩
  obtain ⟨model,post,mt⟩ := out.result
  have nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    rw [mt.regs]
    exact post.nonblocking
  have kept := lookupKept h fr
  have saved := lookupRegisters h fr
  rcases lookupTailS returned index nb caller (saved.words ret) (lookupMode kept key) with
      ⟨n,v,nonblock,proof⟩ | ⟨n,bound,other,proof⟩
  · have plan := SysTransition.Driver.Framed.followStable (k := l) (sig := sig) he selected back proof
      (.refl _) (Frame.refl _)
    refine ⟨_,(plan.map (Q := LookupTickS w e sig) fun _ _ _ _ _ s => Or.inr s).weaken ?_⟩
    rintro _ d ⟨s,b,_,_,y,⟨hy,eq⟩,my,st⟩
    exact ⟨s,b.aperture,y,my,st,.inl ⟨v,hy,nonblock,by rw [eq]; exact kept⟩⟩
  · have plan := SysTransition.Driver.Framed.followStable (k := l) (sig := sig) he selected back proof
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
