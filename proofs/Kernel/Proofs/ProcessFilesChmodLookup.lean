import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessFilesChmodWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Inode PathAt AtPath)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr}

def ChmodLookup (x : PlatformState) (i : Fin 16) (y : View) : Prop :=
  y.regs[0] = 0 → ∀ u : Inode, u.val = (memLoad y.ram 0x123fefc 32).toNat →
    ∀ path, PathAt x i x.cpu.GPR[7].toNat path → AtPath x.cpu.external path u

theorem chmodLookup (plan : ProcessPath.Plan)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (links : ProcessPath.Links (traceWith e sig b j).cpu.external) :
    ChmodResolver (ChmodLookup (traceWith e sig b j) i) w e sig b j i ip := by
  intro l h arr entry t c out span handler inputs kc hm
  have source : ProcessPath.Source (traceWith e sig b j) c i
      (traceWith e sig b j).cpu.GPR[7].toNat := by
    apply arrivedSource ent call arr span
    refine out.frame.mono fun p hp => ⟨hp.1,?_⟩
    intro bad
    apply hp.2
    unfold FamilyFiles.Scratch Window at bad
    unfold Paths.pathScratch Window
    omega
  have va := congrArg BitVec.toNat (out.path.trans arr.scalar.fd)
  obtain ⟨p,_,resolve⟩ := plan (k := t) (s := 0x123fe30) (ret := 0x204342)
    handler inputs kc hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch
    (out.proc.trans entry.proc)
    (by rw [out.buf]; exact ⟨by decide,by decide⟩)
    (by rw [out.name]; exact ⟨by decide,by decide⟩)
    (by rw [out.name,out.buf]; decide) out.outputs (by decide)
  refine ⟨p,Resume.PlanCost.weaken resolve ?_⟩
  rintro _ d ⟨res,z,post,mt⟩
  refine ⟨res,by rw [mt.regs]; exact post.signed.bad,?_⟩
  intro ok u eq path given
  rw [mt.regs] at ok
  apply (post.lookup ok source va links given).present u
  have area : Inside Inputs 0x123fefc 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro q lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
  rw [out.ino,← mt.mem.load (n := 32) area]
  exact eq

end Kernel.Proofs.Direct.ProcessFiles
