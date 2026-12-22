import Kernel.Proofs.AssemblyExecResolver
import Kernel.Proofs.AssemblyExecReady
import Kernel.Proofs.FamilyExecPreLoopMem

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

def LookupKeep (p : Addr) : Prop :=
  ¬ Window 0x123fdb0 208 p ∧ ¬ Window 0x629300 317 p

theorem lookupOutside (h : AtResolveUser rs m z) (mt : Direct.Matches z x)
    {p : Addr} (safe : LookupKeep p) : FsRun.Resolve.outside x 0x123fdb0 p := by
  unfold FsRun.Resolve.outside FsRun.Resolve.scratchSafe FsRun.Resolve.OutsideCopy
  simp only [mt.regs,h.dir,h.ino,h.name,h.buf]
  unfold LookupKeep Window at safe
  unfold Window
  simp only [BitVec.reduceToNat]
  omega

def LookupIndex (v : View) : Prop :=
  v.regs[0] = 0 → (memLoad v.ram 0x123fe7c 32).toNat < 256 ∨
    memLoad v.ram 0x123fe7c 32 = 0xffffffff

theorem lookupIndexAt {v : View} (h : AtResolveUser rs m z) (entry : Direct.Matches z x)
    (post : FsRun.Resolve.Post x 0x123fdb0 0x205039 y) (mt : Direct.Matches y v) :
    LookupIndex v := by
  intro ok
  rw [mt.regs] at ok
  have r := (post.success ok).ino
  rw [entry.regs,h.ino] at r
  have word : Inside Inputs 0x123fe7c 4 :=
    ⟨by decide,by decide,fun _ l u => SlotModel.Workspace.input (.inr (.inl (by
      simp only [BitVec.reduceToNat] at l u
      omega)))⟩
  rw [mt.mem.load (n := 32) word]
  exact r

variable [Kernel.Proofs.NetworkConfig]

theorem lookupStage (handler : KernelHandler w e sig) (sel : Selected w e i a)
    (dma : FlowCert.DmaBacked a.cpu.external) (hm : restricted w a.cpu.external)
    (h : AtResolveUser rs m z) (entry : Direct.Matches z (view a))
    (caller : rs[7] = proc lm i) (cm : CallMem i (view a).ram) (slot : i ≠ 0)
    (cwdOk : (FsRun.Resolve.cwd (view a).ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (KernelObjects.Ramfs.inoParent (view a).ram p).toNat < 256) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (FsRun.Resolve.CallTickS w e sig) cost k a
      (fun l c => FsRun.Resolve.Linked.CallResult w e sig k a 0x123fdb0 0x205039 l c ∧
        Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
        ResolveReturned rs (view c) ∧ LookupIndex (view c) ∧
        Frame (fun p => Inputs p ∧ LookupKeep p) z.ram c.cpu.external) := by
  obtain ⟨cost,pos,plan⟩ := resolveActualPlan (k := k) handler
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

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
