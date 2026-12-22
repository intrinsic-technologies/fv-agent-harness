import Kernel.Proofs.ProcessOutRemove
import Kernel.Proofs.ProcessOutRemoveDenied
import Kernel.Proofs.ProcessOutsideHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Paths.Remove (Kind runOutside outsideSpan)
open RunGuardCold.Fresh (Replied RepliedW FreshKeepW)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {j t n : Nat} {i : Fin 16} {ip : Addr}

private theorem removeWide (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip t c) :
    RepliedW w e sig b j i ip t c := by
  obtain ⟨k,u,pre,ent,path,desc,frame,kp,dk,same,mx,words⟩ := rp.route
  have keep := frame.mono (Q := FreshKeepW i) fun _ hp => hp.1
  exact ⟨⟨k,u,pre,ent,path.map (fun _ _ _ _ _ hit => .inl hit),desc,keep,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    RunGuardCold.Fresh.channelsOf src call pre ent path keep same,
    RunGuardCold.Fresh.fixedOf src call pre ent path same⟩

theorem removeRow (enter : Enter) (reply : WideReply) (resolve : ResolvePrefix) :
    RemoveRow := by
  intro w e sig b j i n ip t physical call num cov lt
  obtain ⟨q,nr⟩ : ∃ q : Kind, (regRax (traceWith e sig b j).cpu).toNat = q.number := by
    rcases num with dir | file
    · exact ⟨.rmdir,dir⟩
    · exact ⟨.unlink,file⟩
  rcases enter physical call nr (by cases q <;> decide) lt with early | ⟨l,lo,hi,keep,arrived⟩
  · exact .inl early
  obtain ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  obtain ⟨cost,pos,run⟩ := runOutside resolve q physical.src call pre ent hist fresh hd mt rd kc hm
  rcases run.history.toPrefix t (Nat.le_of_lt hi) with
    ⟨u,c,steps,ut,_,elapsed,en,nb⟩ | ⟨c,steps⟩
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    have rp := RunGuardCold.Fresh.finishAt physical.src call pre ent hist rd kp dk fresh hd mt en
    have frame := Update.trans keep (outsideSpan steps)
    subst c
    exact reply physical call (removeWide physical.src call rp) nb (by omega) ut frame
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    subst c
    exact .inl (Update.trans keep (outsideSpan steps))

end Kernel.Proofs.Direct.ProcessOutside
