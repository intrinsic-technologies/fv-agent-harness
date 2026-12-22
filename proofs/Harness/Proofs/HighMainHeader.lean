import Harness.Proofs.HighMainReadSpec
import Harness.Proofs.HighMainStable
import Harness.Proofs.ProcessTransportCursorClock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.CoreTransfer JobChannel.Gate
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem header (read : Read) (clock : RequestClock) (post : RequestPost)
    (reject : Rejected) : Header := by
  intro r k n t z root s loop run link rest supply _loaded head empty
  rcases read run link rest head empty with done |
    ⟨l,x,later,after,idle,xs,body,here,bytes,status⟩
  · exact .inl done
  obtain ⟨p,y,a,start,call,resume⟩ := clock body here bytes status
  have sim : Simulates r k t :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  rcases after.walk run.horizon sim (start.join call.cert) with done | ⟨i,le,issue⟩
  · exact .inl done
  rcases issue.clock run.horizon run.view run.dispatch call with done |
    ⟨j,b,v,lt,back,edge,answer⟩
  · exact .inl done
  obtain ⟨u,tested,stable,request,pc⟩ := resume (env := physicalEnv r k t) edge answer
  rcases back.walk run.horizon sim tested with done | ⟨m,le',checked⟩
  · exact .inl done
  split at pc
  · rename_i passed
    have valid : (Main.bootKey r k).isSome = true := by
      cases h : (Main.bootKey r k).isSome
      · simp [Main.checkTime,h] at passed
      · rfl
    obtain ⟨w,path,more,result⟩ := post supply request pc valid
    rcases checked.walk run.horizon sim path with done | ⟨d,le'',last⟩
    · exact .inl done
    try dsimp only at result
    split at result
    · obtain ⟨caller,posting⟩ := result
      exact .inr ⟨d,w,by omega,last,(stable.trans more).rest idle,caller,xs,posting⟩
    · exact .inl (reject run last result)
  · exact .inl (reject (root := root) run checked ⟨_,request.ctx,pc,request.status⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
