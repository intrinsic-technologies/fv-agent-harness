import Kernel.Proofs.ProcessSetupMkdirCopyPlan
import Kernel.Proofs.ProcessSetupMkdirJournal
import Kernel.Proofs.ProcessSetupMkdirFacts
import Kernel.Proofs.FamilyFilesResolveEntry

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

copy_replay Kernel.Proofs.FileReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert
] in
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.Installer.resolve

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.Direct.FsRun
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.ProcessSetup
open Kernel.Proofs.Direct.ProcessFiles
open Kernel.Proofs.Direct.CopyGuard.Caller
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths (MkdirCall)
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {x : View} {rs : Kernel.Proofs.Direct.ProcessRun.Regs} {m : Ram}

def Result (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) : Resume.Post := fun l c =>
  Resolve.CallResult w e sig k a 0x123fe00 0x204628 l c ∧
    ∃ z, Parent (view a) 0x123fe00 0x204628 3 z ∧ Matches z (view c)

theorem resolvePlan (hc : MkdirCall 1 rs m x) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e 1 a)
    (ks : KernelState a) (hm : restricted w a.cpu.external)
    (arg : (view a).regs[6] = 0x10002c0d0) (src : Source (view a).ram)
    (facts : Facts (view a).ram) :
    ∃ cost, Ordinary.Cost e sig (CallTickS w e sig) cost k a (Result w e sig k a) := by
  have st : Stack 0x123fe00 := ⟨by decide,by decide⟩
  have caller : (view a).regs[7] = proc lm 1 := by rw [mt.regs]; exact hc.proc
  have buf : Buffer (view a).regs[2] := by rw [mt.regs,hc.path]; exact ⟨by decide,by decide⟩
  have name : NameBuf (view a).regs[9] := by rw [mt.regs,hc.name]; exact ⟨by decide,by decide⟩
  have sep : Separate (view a).regs[2] 256 (view a).regs[9] 61 := by
    rw [mt.regs,hc.name,hc.path]
    decide
  obtain ⟨n,pre⟩ := copyPlan (k := k) handler inputs.ready ks (mt.pc.trans hc.pc)
    (by rw [mt.regs]; exact hc.sp) st (hc.fetch mt) caller buf
    inputs.layout inputs.tree inputs.back arg src
  suffices ∃ r, Ordinary.Cost e sig (CallTickS w e sig) (17+n+r) k a (Result w e sig k a) by
    obtain ⟨r,run⟩ := this
    exact ⟨17+n+r,run⟩
  apply CopyGuard.Caller.bindVariable (PlanCost.map (Q := CallTickS w e sig)
    (PlanCost.history pre) fun _ _ _ _ _ hit => Or.inl hit)
  rintro j b ⟨span,_,rd,seg,keep,data,y,copy,same,_⟩
  have old := span.map (Q := CopyTick w e sig) fun _ _ _ _ _ hit => copyKept hit.1.1
  have hb := old.fold (fun _ d => restricted w d.cpu.external) hm
    (fun _ _ _ _ prev _ hit => hit.1.1.retain prev)
  obtain ⟨cost,walk⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.Installer.resolve
      copy st buf name sep (hc.outputs mt) (by decide) caller inputs.parents facts.names facts.root facts.work
  have tail := Ordinary.follow (i := j) (P := Widen Registry.PC.Journal.kept)
    (Widen.input fun _ => Registry.PC.Journal.kept_input) handler rd.toReady seg walk same.direct
  refine ⟨cost,PlanCost.map (PlanCost.weaken (PlanCost.history tail) ?_)
    (fun _ _ _ _ _ hit => Or.inr hit)⟩
  rintro l c ⟨path,_,ready',seg',keep',data',_,z,hz,match'⟩
  have route := path.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit
  exact ⟨⟨ready',seg',keep.trans keep',data.trans data',walkRestricted route hb,
    ⟨z,hz.1.original,match'⟩,j,b,old,route⟩,z,hz,match'⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
