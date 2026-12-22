import Kernel.Proofs.ProcessFilesMkdirSetup
import Kernel.Proofs.ProcessFilesMkdirPreserve
import Kernel.Proofs.ProcessPathSemanticsDomain
import Kernel.Proofs.ProcessFilesSeekPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.FsRun.Paths (MkdirMissing)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j : Nat} {ip : Addr}

def MkdirVacant (h z : View) : Prop :=
  MkdirMissing z → ∃ name, ProcessPath.Name z.ram 0x629400 name ∧
    ∀ {m}, Frame FsRun.TableBytes h.ram m →
      ProcessPath.Absent m (memLoad z.ram 0x123fedc 32).toNat name

theorem mkdirResolveVacant (plan : ProcessPath.DomainPlan) :
    ResolveWith MkdirVacant w e sig b j i ip := by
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
  rintro _ _ ⟨result,z,post,rel,scan⟩
  refine ⟨result,z,post.signed,rel,?_⟩
  intro missing
  obtain ⟨name,src,absent⟩ :=
    scan.missing missing.1 (by rw [mt.regs,hc.ino]; exact missing.2.1)
  rw [mt.regs,hc.name] at src
  refine ⟨name,src,?_⟩
  intro m prep
  have no := absent (m := m) (metaTable (m := m) (n := (view a).ram) (fun q hq =>
    (frame q hq).trans (prep q hq).symm))
  rw [mt.regs,hc.dir] at no
  exact no

abbrev MkdirAtVacant := MkdirAtWith MkdirVacant

theorem Regular.mkdirRowVacant {P : Ram → Prop} (plan : ProcessPath.DomainPlan)
    (denied : Regular.DenialRow P) (scalar : Regular.ScalarRow P)
    (step : Regular.AtResult P MkdirAtVacant) : Regular.CallRow P (fun nr => nr = 12) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,_,stop⟩ := mkdirResultWith ent call nr cap (mkdirResolveVacant plan)
    next.order (.inl next.user)
  exact scalar ent call cov next le stop.1 stop.2.1 stop.2.2.1 (step ent call stop old)

end Kernel.Proofs.Direct.ProcessFiles
