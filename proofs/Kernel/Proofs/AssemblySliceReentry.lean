import Kernel.Proofs.AssemblySliceLoopNmi
import Kernel.Proofs.AssemblySliceJoined

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (VisitStep switchWithImage successor)
open SlotModel.SysTransition (PidFresh)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b x y start : PlatformState} {k j l : Nat} {up : Bool} {ip entry sp : Addr}

theorem ReturnedAt.reentered {i : Nat} (out : ReturnedAt w e sig b up j ip entry sp l y)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i)
    (call : IssuedStops w e sig b up i (traceWith e sig b i) j 3 ip) :
    Reentered w e sig b j 3 0 ip entry sp l y := by
  have src := call.entry.1
  have init := (installedAtFirst src.boot (RunGuardCold.adminPath src.boot sig) first).2.1
  have before := (PeerState.first init src.boot).through init.1 call.prior
  have caller := (UserResources.first init src.boot).user call.prior call.caller
  have peers := before.returned call.caller out src.boot
  obtain ⟨k,x,_,hi,_,early,late,land⟩ := out
  have q := land.returned.queued
  have visit := q.pid.freshReturn src.boot land.atPick land.start.registration
    q.runnable land.logs land.split
  have edges := (early.trans late).map (Q := RunEdge w e sig) (fun _ _ _ _ _ tick => tick.step)
  have atY := land.user.cpu.sinceBoot src.boot (src.inv.1.trans edges)
  have here : Here w e sig b l y :=
    ⟨src.boot,atY.covered,atY.atIndex,⟨atY.inv.1,.stop (.user land.user)⟩,atY.intact,atY.cfg⟩
  have next : LaterUser w e sig b l y 1 :=
    ⟨land.user,land.finish.registration,peers,(caller.pid src.boot q.pid).successor src.boot visit⟩
  exact ⟨k,x,q.pid,visit,land.savedImage src.boot (by omega),here,next,.user next⟩

theorem Completed.loopReturn (done : Completed w e source sig b start l) :
    ∃ entry sp, LoopReturn w e sig b 0 entry sp l (traceWith e sig b l) := by
  obtain ⟨_,_,j,_,entry,sp,first,_,req,_,_,_,out,_⟩ := done
  exact ⟨entry,sp,j,_,out.reentered first req.call⟩

theorem Completed.later (done : Completed w e source sig b start l) :
    let y := traceWith e sig b l
    Here w e sig b l y ∧ LaterUser w e sig b l y 1 ∧ Later w e sig b l y ∧
      FxState.ValidSlot y.cpu.external 0 := by
  obtain ⟨_,_,out⟩ := done.loopReturn
  obtain ⟨here,user,next⟩ := out.next
  exact ⟨here,user,next,out.saved⟩

end Kernel.Proofs.Direct.Assembly.Slice
