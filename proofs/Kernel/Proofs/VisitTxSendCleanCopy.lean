import Kernel.Proofs.VisitTxSendCleanBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition
open Direct.SlotModel.StackOnly.HighCert
open Direct.SlotModel.NetRun.Send (Fits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n h p : Nat} {ip : Addr}

theorem copy (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 34)
    (init : AtCut VisitInvariant w e sig b j i a)
    (cut : CallCut e sig b (j+1) (traceWith e sig b (j+1)))
    (stop : ¬ Early (view a)) :
    Plan w e sig b
      (fun k c => Quiet (obsWith e sig b) j k ∧ ∃ p h, Started w e sig b j a p h k c) i a := by
  have online : ¬ offline (view a) := fun off => stop (.inl off)
  have fit : Fits (view a).regs[2] := Classical.byContradiction fun bad => stop (.inr bad)
  have up := rxOnline (c := a) (.refl _) online
  obtain ⟨p,h,rank,mark,bar,regs⟩ := d.controller ent call cut up
  have pre : Idle w e sig b j p h i a := ⟨d.live ent init,up,rank,mark,bar,regs⟩
  obtain ⟨_,_,atD,_,_,_,_,_,args,_⟩ := d.route
  have net := args.netCall atD.origin d.request.2.2.1
  have ready := d.memory.high d.selected ent.src.resources.dma
  obtain ⟨cost,path⟩ := txVisitBooked (kernelHandler call.env) ready d.selected.kernel
    (mark.online up).2 d.service (args.tx nr) net online fit (d.layout ent)
    (d.selected.image.slots 0) (d.selected.memory.slots 0) ready.aperture (.refl _) (.refl _)
  have pool := Pool.copy (x := view a) fit
  refine ⟨17 + (cost + branchCost (view a)),by omega,(pre.booked pool path).weaken ?_⟩
  rintro k c ⟨⟨span,_,post⟩,after⟩
  have prefixPath := d.path.map (Q := RxAnswerTick sig)
    fun _ _ _ _ edge st => rxPrefixAnswer ent.here.boot.1 edge st
  refine ⟨bookedData span,?_,p,h,after,prefixPath.trans (pool.answers span),post,copyFrame fit post,fit,?_⟩
  · intro t lo hi
    by_cases prior : t < i
    · exact d.quiet ent t lo prior
    have step := (span.traced init.actual init.covered).2.2 t (by omega) hi
    unfold Tx.txDoorbellWrites
    rw [step.1.1.trace.trace.quiet.1.2.2]
    rfl
  rcases d.copyResult post with bad | ⟨f,src⟩
  · exact .inl bad
  · exact .inr ⟨f,src,copySettings fit post (d.settings ent call online)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
