import Kernel.Proofs.LoaderBoundaryColdSystem
import Kernel.Proofs.LoaderBoundaryColdAssembly
import Kernel.Proofs.LoaderBoundaryColdTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringReady)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i n : Nat} {x : View} {Q R : View → Prop} {S : Resume.Post}

abbrev ColdEvidence.controlled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ColdEvidence w e sig k a c o ∧ RunControl a

open ColdEvidence (controlled)

theorem ColdEvidence.finish (strings : StringReady b) (mt : Matches x (view b))
    (path : Resume.PlanCost e sig (controlled w e sig) n i b
      (fun _ c => Joined w e b (KeepsDirection x Q) c)) :
    Resume.PlanCost e sig (controlled w e sig) n i b (fun _ c => Arrival w e b Q c) := by
  apply path.history.weaken
  rintro _ c ⟨span,_,post⟩
  exact arriveCold strings mt (pcES (w := w) (span.map fun _ _ _ _ _ s => s.1.1)) post

theorem ColdEvidence.low (he : EnvValid c6iMetalLayout e) (h : Linked w e b)
    (strings : StringReady b) (proof : Direction.LowGuard n x Q)
    (mt : Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (controlled w e sig) n i b (fun _ c => Arrival w e b Q c) := by
  have start : ColdCursor w e b (KeepsDirection x Q) n i b :=
    ⟨h.low,.refl _,x,Direction.LowGuard.keep proof,mt,fr⟩
  apply ColdEvidence.finish strings mt
  refine .segment (Inv := ColdCursor w e b (KeepsDirection x Q)) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start
    coldNormalControlled (coldPausesControlled he)
    id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,kept,y,fin,matchY,frame⟩
  cases fin with
  | done result => exact ⟨h.afterLow kept post,kept.modules,y,result,matchY,frame⟩

theorem ColdEvidence.append
    (first : Resume.Plan e sig (controlled w e sig) i b (fun _ c => Arrival w e b Q c))
    (next : ∀ {k u y}, Linked w e u → StringReady u → Q y → Matches y (view u) →
      Frame (Resume.StableByte w) y.ram u.cpu.external →
      Resume.Plan e sig (controlled w e sig) k u (fun _ c => Arrival w e u R c)) :
    Resume.Plan e sig (controlled w e sig) i b (fun _ c => Arrival w e b R c) := by
  apply first.bind
  rintro k u ⟨prior,strings⟩
  obtain ⟨y,post,mt,fr⟩ := prior.2.2
  exact (next prior.1 strings post mt fr).weaken fun later => ⟨prior.trans later.1,later.2⟩

theorem ColdEvidence.ticks (hw : valid w)
    (path : Resume.Plan e sig (controlled w e sig) i b S) (hm : restricted w b.cpu.external) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b
      (fun j c => S j c ∧ restricted w c.cpu.external ∧ Span e sig (ColdEvidence w e sig) i b j c) := by
  let H : Resume.Post := fun j c =>
    restricted w c.cpu.external ∧ Span e sig (ColdEvidence w e sig) i b j c
  have start : H i b := ⟨hm,.zero _ _⟩
  have full : Resume.Plan e sig (BootPair.Paired w e sig (controlled w e sig)) i b
      (fun j c => S j c ∧ H j c) := by
    apply BootPair.planPairedWith path start
    rintro k a d o edge ⟨step,_⟩ ⟨rest,span⟩
    obtain ⟨replay,keep⟩ := Mixed.replay step.1.1.1.1.1 rest
    exact ⟨replay,keep,span.snoc edge step⟩
  exact full.map fun _ _ _ _ _ s => coldTick ⟨⟨s.1.1.step hw,s.1.2⟩,s.2⟩

theorem ColdEvidence.handoff (hw : valid w)
    (path : Resume.Plan e sig (controlled w e sig) i b (fun _ c => Arrival w e b Q c))
    (hm : restricted w b.cpu.external) (metadata : Metadata.Backed b.cpu.external)
    (get : ∀ y, Q y → ∃ x, RoleLoader.Handoff x y ∧ ServiceInput y.ram)
    (atI : traceWith e sig model i = b) (cov : CoveredPrefix e sig model i)
    (before : PC.Before (traceWith e sig model) i) (prior : UserRun.TableFrame model b) :
    Resume.Plan e sig (Assembly.Tick w e sig model) i b
      (fun j c => Arrival w e b Q c ∧ ColdHandoff w e b c ∧ restricted w c.cpu.external ∧
        Span e sig (ColdEvidence w e sig) i b j c ∧ CoveredPrefix e sig model j ∧
        traceWith e sig model j = c ∧ PC.Before (traceWith e sig model) j ∧
        UserRun.TableFrame model c) := by
  apply (ColdEvidence.ticks (model := model) hw path hm).weaken
  rintro j c ⟨arr,rest,span⟩
  obtain ⟨covered,atJ,_⟩ := span.traced atI cov
  have full := span.map (Q := ColdStep w e sig) (fun _ _ _ _ _ step => step.step hw)
  have framed := full.map (Q := LoaderStep w e sig) (fun _ _ _ _ _ step => step.1)
  refine ⟨arr,coldHandoff full metadata (arr.weaken get),rest,span,covered,atJ,
    before.through atI cov framed,?_⟩
  exact framed.fold (fun _ u => UserRun.TableFrame model u) prior
    fun _ _ _ _ prev _ step => prev.trans step.1.2

end Kernel.Proofs.Direct.LoaderBoundary
