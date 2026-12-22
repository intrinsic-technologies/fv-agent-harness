import Kernel.Proofs.RunGuardPhysicalTeardownBell
import Kernel.Proofs.SysCallAdminDestroyRun
import Kernel.Proofs.NicBarNetTxTeardownVisit
import Kernel.Proofs.VisitTxSendBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
open SlotModel.NetRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

open Direct.NetRun.DenialVisit (AdminCut)
open SlotModel.NetRow (RxLeaf rxLeafProgress)
open SlotModel.NetRow.VisitTx (FailedCut)
open SlotModel.NetRun.Admin.X.Low (AdminSplit)
variable {a : PlatformState} {l : Nat} {cmd : DestroyCommand}

theorem Before.failed (cut : FailedCut w e sig b j a k x) : Before w e sig b k x := by
  obtain ⟨_,_,_,_,_,_,_,fly⟩ := cut.failed
  exact .start fly.flight fly.regs

theorem After.ordinary (post : After w e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (RxLeaf w e sig) k x l y) : After w e sig b l y :=
  post.guarded hb (path.map fun _ _ _ _ _ s => (rxLeafProgress hb.1 s).guarded)

theorem Track.destroy {A : Prop} (packet : Track A w e sig b j p f k x)
    (previous : cmd = .cq → PastSq e sig b j k)
    (cut : AdminCut w e sig b cmd r live k x)
    (split : AdminSplit w e sig b cmd r live h k x l y) :
    After w e sig b l y := by
  obtain ⟨u,v,t,z,setup,_,atBell,data,tail,_,result,_,issued,hist,_,head,active,_,poll⟩ := split
  have order : k ≤ u :=
    setup.fold (fun n _ => k ≤ n) (Nat.le_refl k) fun _ _ _ _ prior _ _ => Nat.le.step prior
  have pre := (packet.through cut.boot cut.idle
    (setup.map fun _ _ _ _ _ s => preStep s)).1
  have post := pre.afterBell (fun eq => (previous eq).later order)
    atBell data tail result issued hist head active
  exact post.poll cut.boot poll

theorem Before.sq (pre : Before w e sig b k x) (cut : AdminCut w e sig b .sq r live k x)
    (split : AdminSplit w e sig b .sq r live h k x l y) :
    After w e sig b l y := by
  obtain ⟨_,_,_,_,packet⟩ := pre
  exact packet.destroy (fun eq => by contradiction) cut split

theorem After.cq (pre : After w e sig b k x) (cut : AdminCut w e sig b .cq r live k x)
    (split : AdminSplit w e sig b .cq r live h k x l y) :
    After w e sig b l y := by
  obtain ⟨_,_,_,_,_,packet,old⟩ := pre
  exact packet.destroy (fun _ => old) cut split

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
