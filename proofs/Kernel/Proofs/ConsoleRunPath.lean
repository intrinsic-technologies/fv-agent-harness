import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunAssemble
import Kernel.Proofs.ConsoleRunReportCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i j : Nat} {up : Bool}

private theorem pathOfPlan {R : Resume.Post}
    (h : Resume.Plan e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b R) :
    Resume.Plan e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b (fun j c =>
      Span e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b j c ∧ R j c) := by
  induction h with
  | here r => exact .here ⟨.zero _ _,r⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down post =>
    let full : Resume.Assertion A := fun x j c =>
      Span e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b j c ∧ Inv x j c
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

structure Complete (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (up : Bool) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop
    extends Returned w e sig b₀ b j c where
  path : Span e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b j c
  status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j up

theorem preserveStatus (pos : Position w e sig b₀ i b)
    (status : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (path : Resume.Plan e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b (Returned w e sig b₀ b)) :
    Resume.Plan e sig (Check Kernel.Proofs.selectedDestination w e sig b₀) i b (Complete w e sig b₀ up i b) := by
  apply (pathOfPlan path).weaken
  rintro j c ⟨steps,out⟩
  have flag := flagFrame (out.frame.mono (fieldsKept pos.ready.cpu.world))
  exact ⟨out,steps,status.through pos.atIndex pos.covered pos.ready.dma steps
    (fun _ _ _ _ _ chk => chk.barFrame) flag⟩

end Kernel.Proofs.Direct.Console.Report
