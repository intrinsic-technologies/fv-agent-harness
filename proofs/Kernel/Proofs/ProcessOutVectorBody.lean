import Kernel.Proofs.ProcessOutVectorMoves
import Kernel.Proofs.ProcessOutWriteSpan
import Kernel.Proofs.ProcessFilesSeekPhysical
import Kernel.Proofs.ProcessOutVectorReply
import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.FamilyVectorIOFreshWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private def allCuts : VectorPolicy where
  eligible := fun m i _ => WriteTargets m i
  channels := fun h same => h.channels same
  check := WriteCheck
  step := fun hit fr _ => ⟨hit,.of_agree (metaTable fr)⟩
  keep := fun _ => True
  frame := fun _ _ => trivial

theorem vectorPlan (calls : WritePlan) : VectorPlan := by
  have scalar : allCuts.Scalar := by
    intro w e sig a i s ret k C he hw Ci src targets ready seg kc
    obtain ⟨n,pos,path⟩ := calls (C := C) (sig := sig) (k := k) he hw Ci src targets ready seg kc
    exact ⟨n,pos,⟨path.weaken fun h => ⟨h.1,id⟩⟩⟩
  have go : allCuts.Vector := SlotModel.VectorIO.Writev.Outside.replay scalar
  intro w e sig a i t ret j C he h env deep Ci targets ready seg fs io kc
  obtain ⟨n,pos,p⟩ := go (C := C) (sig := sig) (j := j) he h env deep Ci targets ready seg fs io kc
  exact ⟨n,pos,p.path.weaken fun r => r.1⟩

theorem vectorRow (enter : Enter) (reply : WriteReply) (targets : WriteTargetsAtEntry)
    (plan : VectorPlan) : VectorRow := by
  intro w e sig b j i n ip t entry call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 3 at nr
  rcases enter entry call nr (by decide) lt with early | ⟨l,jl,hl,before,arrived⟩
  · exact .inl early
  have safe := (targets entry).atArrived arrived
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,_,_,_,fresh,hd,mt⟩ := id arrived
  obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
    writevFreshEntry call entry.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,body⟩ := plan (C := i ≠ 0) (sig := sig) (j := l)
    call.env caller env (by decide) id safe ready seg fs io code
  have covered := cov.mono (Nat.le_of_lt hl)
  rcases body.until (Nat.le_of_lt hl) with ⟨r,c,path,long,hi,post,cc⟩ | ⟨c,path⟩
  · have actual := (path.traced rfl covered).2.1
    subst c
    obtain ⟨ticks,secure,mx,after⟩ := writeBody arrived path
    have rp := finishAt entry.src call pre src hist rd kp dk fresh hd mt
      (writevEndAt kc ticks secure mx post cc)
    have three : regRax (traceWith e sig b j).cpu = 3 := BitVec.eq_of_toNat_eq nr
    exact reply entry call rp (by rw [three]; unfold Assembly.Slice.RetryNumber; decide)
      (by omega) hi (Update.trans before after)
  have actual := (path.traced rfl covered).2.1
  subst c
  exact .inl (Update.trans before (writeBody arrived path).2.2.2)

end Kernel.Proofs.Direct.ProcessOutside
