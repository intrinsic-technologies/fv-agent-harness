import Kernel.Proofs.ProcessOutsideStatFd
import Kernel.Proofs.ProcessOutsideStatPath
import Kernel.Proofs.ProcessOutsidePlan
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutsideHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (Replied RepliedW FreshKeepW finishAt channelsOf fixedOf)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Stat

theorem wide {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {j n l : Nat} {i : Fin 16} {ip : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip l c) : RepliedW w e sig b j i ip l c := by
  obtain ⟨k,a,pre,src,body,tables,fr,kp,dk,same,mx,words⟩ := rp.route
  have keep : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => hp.1
  exact ⟨⟨k,a,pre,src,body.map (fun _ _ _ _ _ hit => .inl hit),tables,keep,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    channelsOf ent.src call pre src body keep same,fixedOf ent.src call pre src body same⟩

end Stat

theorem statRow (enter : Enter) (reply : WideReply) (resolve : ResolvePrefix) :
    Row (fun r => r = 7 ∨ r = 8 ∨ r = 9) := by
  intro w e sig b j i n ip t ent call ok cov lt
  rcases enter ent call rfl (by omega) lt with done | ⟨l,lo,hi,prior,arrived⟩
  · exact .inl done
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have path : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Stat.Step cost l (traceWith e sig b l)
      (SlotModel.FsRun.FamilyFiles.StatEnd w e sig b l (traceWith e sig b l)) := by
    rcases ok with fd | name
    · rw [fd] at hd
      exact Stat.descriptor ent.src call pre src hist fresh hd mt rd kc kp hm
    have pc : (view (traceWith e sig b l)).pc = 0x204250 := by
      rw [mt.pc,hd.pc]
      rcases name with small | big
      · rw [small]; rfl
      · rw [big]; rfl
    exact Stat.pathname resolve ent.src call pre src hist fresh hd mt pc rd kc hm
  obtain ⟨cost,pos,run⟩ := path
  have le := Nat.le_of_lt hi
  rcases toPoint rfl (cov.mono le) le run.history.toPrefix
      (Preserves.of_step fun _ hit => metadata hit) with done |
        ⟨u,_,before,through,_,long,en,nb⟩
  · exact .inl (prior.trans done)
  have rp := finishAt ent.src call pre src hist rd kp dk fresh hd mt en
  exact reply ent call (Stat.wide ent call rp) nb (by omega) (Nat.le_of_lt before)
    (prior.trans through)

end Kernel.Proofs.Direct.ProcessOutside
