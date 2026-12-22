import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunDirection
import Kernel.Proofs.ConsoleRunPath

namespace Kernel.Proofs.Direct.Console.Framed.Report
open Kernel.Proofs.Direct.Console.Report Kernel.Proofs.Registry
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i j : Nat} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem pathOfPlan {P : Direct.Check} {R : Resume.Post}
    (h : Resume.Plan e sig P i b R) :
    Resume.Plan e sig P i b (fun j c =>
      Span e sig P i b j c ∧ R j c) := by
  induction h with
  | here r => exact .here ⟨.zero _ _,r⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down post =>
    let full : Resume.Assertion A := fun x j c =>
      Span e sig P i b j c ∧ Inv x j c
    have start : full a i b := ⟨.zero _ _,init⟩
    refine .segment (G := G) (Next := Next) (Done := Done) start ?_ ?_ rank down ?_
    · rintro x k y ⟨pre,inv⟩ more ng
      obtain ⟨z,d,o,mv,edge,chk,fwd,carry⟩ := normal inv more ng
      exact ⟨z,d,o,mv,edge,chk,⟨pre.snoc edge chk,fwd⟩,carry⟩
    · rintro x k y ⟨pre,inv⟩ more go
      obtain ⟨l,d,det,fwd,spent⟩ := pause inv more go
      exact ⟨l,d,det,⟨pre.trans det.span,fwd⟩,spent⟩
    · exact fun done inv => ⟨inv.1,post done inv.2⟩
  | bind _ _ ih next =>
    apply ih.bind
    rintro k y ⟨pre,inv⟩
    exact (next inv).weaken (fun last => ⟨pre.trans last.1,last.2⟩)

theorem preserveStatus (pos : Position w e sig b₀ i b)
    (status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (path : Plan e sig (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b (Returned w e sig b₀ b)) :
    Plan e sig (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b (Complete w e sig b₀ up i b) := by
  unfold Plan at *
  apply (pathOfPlan path).weaken
  rintro j c ⟨protectedPath,out,df⟩
  have steps : Span e sig (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b₀) i b j c :=
    protectedPath.map (fun _ _ _ _ _ h => h.1)
  have flag := flagFrame (out.frame.mono (fieldsKept pos.ready.cpu.world))
  exact ⟨⟨out,steps,status.through pos.atIndex pos.covered pos.ready.dma steps
    (fun _ _ _ _ _ chk => chk.barFrame) flag⟩,df⟩

end Kernel.Proofs.Direct.Console.Framed.Report
