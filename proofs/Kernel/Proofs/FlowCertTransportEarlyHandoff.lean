import Kernel.Proofs.FlowCertTransportEarlySafe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open LoaderBoundary
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i n : Nat} {x : View} {Q R : View → Prop} {S : Resume.Post}

theorem loaderTicks (hw : valid w)
    (path : Resume.Plan e sig (SafeKept (ColdEvidence.controlled w e sig)) i b S) (hm : restricted w b.cpu.external) :
    Resume.Plan e sig (SafeKept (Assembly.Tick w e sig model)) i b
      (fun j c => S j c ∧ restricted w c.cpu.external ∧ Span e sig (ColdEvidence w e sig) i b j c) := by
  let H : Resume.Post := fun j c =>
    restricted w c.cpu.external ∧ Span e sig (ColdEvidence w e sig) i b j c
  have start : H i b := ⟨hm,.zero _ _⟩
  have full : Resume.Plan e sig (BootPair.Paired w e sig (SafeKept (ColdEvidence.controlled w e sig))) i b
      (fun j c => S j c ∧ H j c) := by
    apply BootPair.planPairedWith path start
    rintro k a d o edge check ⟨rest,span⟩
    have step := check.logged.1.1
    obtain ⟨replay,keep⟩ := Mixed.replay step.1.1.1.1.1 rest
    exact ⟨replay,keep,span.snoc edge step⟩
  exact full.map fun _ _ _ _ _ s =>
    s.1.relabel (coldTick ⟨⟨s.1.logged.1.1.step hw,s.1.logged.1.2⟩,s.2⟩)

theorem loaderHandoff (hw : valid w)
    (path : Resume.Plan e sig (SafeKept (ColdEvidence.controlled w e sig)) i b (fun _ c => Arrival w e b Q c))
    (hm : restricted w b.cpu.external) (metadata : Metadata.Backed b.cpu.external)
    (get : ∀ y, Q y → ∃ x, RoleLoader.Handoff x y ∧ ServiceInput y.ram)
    (atI : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (before : PC.Before (traceWith e sig model) i) (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (SafeKept (Assembly.Tick w e sig model)) i b
      (fun j c => Arrival w e b Q c ∧ ColdHandoff w e b c ∧ restricted w c.cpu.external ∧
        Span e sig (ColdEvidence w e sig) i b j c ∧ CoveredPrefix e sig model j ∧
        traceWith e sig model j = c ∧ PC.Before (traceWith e sig model) j ∧
        UserRun.TableFrame model c) := by
  apply (loaderTicks (model := model) hw path hm).weaken
  rintro j c ⟨arr,rest,span⟩
  obtain ⟨covered,atJ,_⟩ := span.traced atI cov
  have full := span.map (Q := ColdStep w e sig) (fun _ _ _ _ _ step => step.step hw)
  have framed := full.map (Q := LoaderStep w e sig) (fun _ _ _ _ _ step => step.1)
  refine ⟨arr,coldHandoff full metadata (arr.weaken get),rest,span,covered,atJ,
    before.through atI cov framed,?_⟩
  exact framed.fold (fun _ u => UserRun.TableFrame model u) prior
    fun _ _ _ _ prev _ step => prev.trans step.1.2

end Kernel.Proofs.Direct.NetRun.Early
