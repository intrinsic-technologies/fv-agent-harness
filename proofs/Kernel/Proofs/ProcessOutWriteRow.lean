import Kernel.Proofs.ProcessOutWriteSpan
import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.ProcessOutVectorReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem writeRow (enter : Enter) (reply : WriteReply) (targets : WriteTargetsAtEntry)
    (plan : WritePlan) : WriteRow := by
  intro w e sig b j i n ip t entry call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 1 at nr
  rcases enter entry call nr (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  have safe := (targets entry).atArrived arrived
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,_,_,_,fresh,hd,mt⟩ := id arrived
  obtain ⟨ready,seg,wsrc,code⟩ := writeEntry call entry.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,body⟩ := plan (C := i ≠ 0) (sig := sig) (k := l)
    call.env rd.world id wsrc safe ready seg code
  have covered := cov.mono (Nat.le_of_lt hl)
  rcases body.until (Nat.le_of_lt hl) with
    ⟨r,c,path,long,hi,⟨post,cc⟩,_⟩ | ⟨c,path⟩
  · have actual := (path.traced rfl covered).2.1
    subst c
    obtain ⟨ticks,secure,mx,after⟩ := writeBody arrived path
    have rp := finishOf entry.src call pre src hist rd kc kp dk fresh hd mt ticks secure mx post
      (fun _ out => writeDone rfl wsrc out) cc
    have one : regRax (traceWith e sig b j).cpu = 1 := BitVec.eq_of_toNat_eq nr
    exact reply entry call rp (by rw [one]; unfold Assembly.Slice.RetryNumber; decide) (by omega) hi
      (Update.trans before after)
  have actual := (path.traced rfl covered).2.1
  subst c
  exact .inl (Update.trans before (writeBody arrived path).2.2.2)

end Kernel.Proofs.Direct.ProcessOutside
