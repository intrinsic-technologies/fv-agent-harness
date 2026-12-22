import Kernel.Proofs.ProcessOutRemoveBytesBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.Paths.Remove (Kind runBytes)
open RunGuardCold.Fresh (Replied RepliedW FreshKeepW)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {j t n : Nat} {i : Fin 16} {ip : Addr}

private theorem bytesWide (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip t c) :
    RepliedW w e sig b j i ip t c := by
  obtain ⟨k,u,pre,ent,path,desc,frame,kp,dk,same,mx,words⟩ := rp.route
  have keep := frame.mono (Q := FreshKeepW i) fun _ hp => hp.1
  exact ⟨⟨k,u,pre,ent,path.map (fun _ _ _ _ _ hit => .inl hit),desc,keep,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    RunGuardCold.Fresh.channelsOf src call pre ent path keep same,
    RunGuardCold.Fresh.fixedOf src call pre ent path same⟩

theorem permitted (resolve : ResolvePrefix) (put : InodePutIntact) : Permitted := by
  intro w e sig b j i n ip l h num physical call arrived which
  obtain ⟨q,nr⟩ : ∃ q : Kind, num = q.number := by
    rcases which with dir | file
    · exact ⟨.rmdir,dir⟩
    · exact ⟨.unlink,file⟩
  rw [nr] at arrived
  obtain ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  obtain ⟨cost,pos,run⟩ := runBytes resolve put q physical.src call pre ent hist fresh hd mt rd kc hm
  refine ⟨cost,pos,run.weaken ?_⟩
  rintro _ _ ⟨en,nb,frames⟩
  have rp := RunGuardCold.Fresh.finishAt physical.src call pre ent hist rd kp dk fresh hd mt en
  exact ⟨bytesWide physical.src call rp,nb,frames⟩

end Kernel.Proofs.Direct.ProcessOutside.Remove
