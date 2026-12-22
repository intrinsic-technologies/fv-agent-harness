import Kernel.Proofs.ProcessFileRegularParentSpec
import Kernel.Proofs.ProcessFilesMkdirVacant

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.FsRun.Paths (MkdirMissing)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j : Nat} {ip : Addr}

def MkdirParentTag (h z : View) : Prop :=
  MkdirMissing z → ∀ {m}, Frame FsRun.TableBytes h.ram m →
    ∃ d : Inode, d.val = (memLoad z.ram 0x123fedc 32).toNat ∧ DirTag m d

theorem mkdirResolveParent (plan : LivePlan) :
    ResolveWith MkdirParentTag w e sig b j i ip := by
  intro l h _ k a x hc mt _ handler inputs ks hm
  have frame : Frame FsRun.TableBytes (view h).ram (view a).ram := by
    refine (hc.frame.mono ?_).trans (mt.mem.mono fun _ hp => hp.records.input)
    intro q hq
    have low := hq.records
    unfold FsRun.Records at low
    unfold Window
    omega
  obtain ⟨cost,_,run⟩ := plan (s := 0x123fe00) (ret := 0x204628) (k := k) handler inputs ks hm
    (mt.pc.trans hc.pc) (by rw [mt.regs]; exact hc.sp) ⟨by decide,by decide⟩ (hc.fetch mt)
    (by rw [mt.regs]; exact hc.proc) (by rw [mt.regs,hc.path]; exact ⟨by decide,by decide⟩)
    (by rw [mt.regs,hc.name]; exact ⟨by decide,by decide⟩)
    (by rw [mt.regs,hc.name,hc.path]; decide) (hc.outputs mt) (by decide)
  refine ⟨cost,CopyGuard.Caller.PlanCost.weaken run ?_⟩
  rintro _ _ ⟨result,z,post,rel,_,live⟩
  refine ⟨result,z,post.signed,rel,?_⟩
  intro missing m prep
  have eq := metaTable (m := m) (n := (view a).ram) (fun q hq =>
    (frame q hq).trans (prep q hq).symm)
  obtain ⟨d,atDir,tag⟩ := live.directory missing.1
    (by rw [mt.regs,hc.name]; exact missing.2.2) eq
  rw [mt.regs,hc.dir] at atDir
  exact ⟨d,atDir,tag⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
