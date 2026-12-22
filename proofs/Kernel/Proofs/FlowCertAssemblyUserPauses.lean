import Kernel.Proofs.FlowCertAssemblyUserAdvance
import Kernel.Proofs.RunNmiFetch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

theorem User.firstNmi (src : User w e sig b k x i) (p : Here w e sig b k x)
    (trip : RunNmi.UserRoundTrip i w e sig k x y z o r) :
    Advance w e sig b k x ∧ Stop w e sig b (k+1) y ∧ Here w e sig b (k+1) y := by
  have out := Stop.userNmi src p.atIndex trip
  exact ⟨⟨trip.modelEnter,.inr ⟨_,_,trip.trip.enter,trip.runEnter,trip.handlerControl,.stop out⟩⟩,
    out,hereNext p trip.trip.enter trip.runEnter trip.handlerControl out⟩

theorem initNmi (p : Here w e sig b k x)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (trip : RunNmi.UserRoundTrip i w e sig k x y z o r) :
    RunService.Unused e sig b (k+2) z ∨ ∃ h, RunService.Marked e sig b h (k+2) z := by
  rcases init with unused | ⟨h,m⟩
  · exact .inl (unused.nmi p.boot trip)
  · exact .inr ⟨h,m.roundTrip p.boot p.covered trip⟩

theorem User.pauseSpan (src : User w e sig b k x i) (p : Here w e sig b k x)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (pauses : RunNmi.UserPauses i w e sig k x l z) :
    User w e sig b l z i ∧ Here w e sig b l z ∧
    (RunService.Unused e sig b l z ∨ ∃ h, RunService.Marked e sig b h l z) ∧
    Span e sig (fun j u _ _ => Here w e sig b j u ∧ Stop w e sig b j u ∧ Advance w e sig b j u)
      k x l z := by
  induction pauses with
  | nil => exact ⟨src,p,init,.zero _ _⟩
  | @cons k j a d c last s t trip _ rest =>
    obtain ⟨first,stop,middle⟩ := src.firstNmi p trip
    obtain ⟨edge,tick,ctl,user⟩ := src.nmiReturn p.atIndex trip middle init
    have second : Advance w e sig b (k+1) d :=
      ⟨tick.replay,.inr ⟨c,t,edge,tick.step,ctl,.stop (.user user)⟩⟩
    have next := hereNext middle edge tick.step ctl (.user user)
    obtain ⟨final,boundary,device,path⟩ := rest user next (initNmi p init trip)
    refine ⟨final,boundary,device,?_⟩
    exact (trip.trip.detour
      (P := fun j u _ _ => Here w e sig b j u ∧ Stop w e sig b j u ∧ Advance w e sig b j u)
      ⟨p,.user src,first⟩ ⟨middle,stop,second⟩).span.trans path

end Kernel.Proofs.Direct.Assembly
